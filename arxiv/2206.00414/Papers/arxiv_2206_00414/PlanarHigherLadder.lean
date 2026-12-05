module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John. D. Gibbon, Kolluru Venkata Kiran,
   Nadia Bihari Padhan, Rahul Pandit, "An analytical and computational study of the
   incompressible Toner-Tu Equations", arXiv:2206.00414v2, https://arxiv.org/abs/2206.00414,
   DOI: https://doi.org/10.1016/j.physd.2022.133594. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00414.PlanarGradHierarchy

import PaperLib.Analysis.PDE.PeriodicSolenoidal
import PaperLib.Analysis.Sobolev.PeriodicAgmonMoser
import PaperLib.Analysis.Sobolev.PeriodicIteratedDerivative
import PaperLib.Analysis.Sobolev.PeriodicLogConvexity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Higher-Order Planar Sobolev Ladder `H_n` and `P_{n,1}` Time-Average Estimates

This module formalizes the higher-order Moser–Sobolev differential inequalities for `H_n`
(`n \ge 1`) in arbitrary dimension `d` and the resulting two-dimensional (`d = 2`) ratio bounds
`\langle H_{n+1} / (H_n + \eta) \rangle_T` and inductive `\langle P_{n,1} \rangle_T` estimates
(`n \ge 2`) of `arXiv:2206.00414v2` under standard Lean axioms.

## Main declarations

Within `Papers.arxiv_2206_00414`:

* `exists_sobolevH_deriv_le_moser`, `exists_sobolevH_deriv_le`.
* `planarNormP_one_eq_sobolevH_rpow`.
* `exists_timeAvg_sobolevH_succ_div_add_le`, `exists_timeAvg_sobolevH_succ_div_le`,
  `exists_limsup_timeAvg_sobolevH_succ_div_add_le`,
  `exists_limsup_timeAvg_sobolevH_succ_div_add_le_of_dominant`.
* `exists_timeAvg_planarNormP_one_succ_le_of_dominant`,
  `exists_limsup_timeAvg_planarNormP_one_succ_le_of_dominant`,
  `exists_limsup_timeAvg_planarNormP_one_succ_le_of_dominant_alt`,
  `exists_limsup_timeAvg_planarNormP_one_succ_eq_zero_of_lt`,
  `exists_limsup_timeAvg_planarNormP_one_succ_le_of_reBeta_le`,
  `exists_timeAvg_planarNormP_one_succ_le`,
  `exists_limsup_timeAvg_planarNormP_one_succ_le`.

## Source correspondence

* `arxiv-2.tex` (`arXiv:2206.00414v2`):
  * `\label{P1a}`, `\label{pn1}`–`\label{Pn6}`.

## Formalization Notes

* For `\label{pn3}`–`\label{pn4}`, division by `H_n` requires either a positivity hypothesis
  `0 < H_n(u(t))` (yielding an explicit logarithmic boundary term `(Re_ν / T) log(H_n(0)/H_n(T))`,
  `exists_timeAvg_sobolevH_succ_div_le`) or platform regularization `H_n + \eta` (`\eta > 0`,
  `exists_timeAvg_sobolevH_succ_div_add_le`).
-/

public section

noncomputable section

namespace Papers.arxiv_2206_00414

open Filter InnerProductSpace MeasureTheory PeriodicBox Set Topology
open scoped ContDiff Gradient InnerProductSpace Laplacian Pointwise Real

/-! ### 1. Private Calculus, Continuity, and Algebraic Helpers -/

private lemma int_box {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : Continuous f) :
    IntegrableOn f (unitPeriodicBox d) volume :=
  hf.continuousOn.integrableOn_compact (isCompact_unitPeriodicBox d)

private lemma multiPartialDeriv_zero_fun {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    ∀ {n : ℕ} (α : Fin n → Fin d) (x : EuclideanSpace ℝ (Fin d)),
      multiPartialDeriv α (0 : EuclideanSpace ℝ (Fin d) → E) x = 0
  | 0, _, _ => rfl
  | _ + 1, α, x => by
    have hfun : multiPartialDeriv (Fin.tail α) (0 : EuclideanSpace ℝ (Fin d) → E) = 0 :=
      funext fun y ↦ multiPartialDeriv_zero_fun (Fin.tail α) y
    rw [multiPartialDeriv_succ, hfun, coordPartial_zero, Pi.zero_apply]

private lemma multiPartialDeriv_add {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ {n : ℕ} (α : Fin n → Fin d) {f g : EuclideanSpace ℝ (Fin d) → E},
      ContDiff ℝ n f → ContDiff ℝ n g → ∀ x,
        multiPartialDeriv α (fun y ↦ f y + g y) x =
          multiPartialDeriv α f x + multiPartialDeriv α g x
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, α, f, g, hf, hg, x => by
    have hf' : ContDiff ℝ n f := hf.of_le (by norm_cast; omega)
    have hg' : ContDiff ℝ n g := hg.of_le (by norm_cast; omega)
    have hfun : multiPartialDeriv (Fin.tail α) (fun y ↦ f y + g y) =
        fun y ↦ multiPartialDeriv (Fin.tail α) f y + multiPartialDeriv (Fin.tail α) g y :=
      funext fun y ↦ multiPartialDeriv_add (Fin.tail α) hf' hg' y
    have hcast : ((n + 1 : ℕ) : WithTop ℕ∞) = (1 : WithTop ℕ∞) + n := by norm_cast; omega
    have hdf := ((hcast ▸ hf).boxMultiPartialDeriv (Fin.tail α)).differentiable one_ne_zero x
    have hdg := ((hcast ▸ hg).boxMultiPartialDeriv (Fin.tail α)).differentiable one_ne_zero x
    rw [multiPartialDeriv_succ, hfun, coordPartial_add hdf hdg, multiPartialDeriv_succ,
      multiPartialDeriv_succ]

private lemma multiPartialDeriv_sub {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (α : Fin n → Fin d) {f g : EuclideanSpace ℝ (Fin d) → E}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (x : EuclideanSpace ℝ (Fin d)) :
    multiPartialDeriv α (fun y ↦ f y - g y) x =
      multiPartialDeriv α f x - multiPartialDeriv α g x := by
  have hsub : (fun y ↦ f y - g y) = fun y ↦ f y + (-1 : ℝ) • g y :=
    funext fun y ↦ by simp [sub_eq_add_neg]
  rw [hsub, multiPartialDeriv_add α hf (hg.const_smul (-1)) x,
    multiPartialDeriv_const_smul, neg_one_smul, sub_eq_add_neg]

private lemma multiPartialDeriv_finSum {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} (s : Finset ι) :
    ∀ {n : ℕ} (α : Fin n → Fin d) {F : ι → EuclideanSpace ℝ (Fin d) → E},
      (∀ i ∈ s, ContDiff ℝ n (F i)) → ∀ x,
        multiPartialDeriv α (fun y ↦ ∑ i ∈ s, F i y) x =
          ∑ i ∈ s, multiPartialDeriv α (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => intro n α F _ x; simp only [Finset.sum_empty]; exact multiPartialDeriv_zero_fun α x
  | insert a s ha ih =>
    intro n α F hF x
    have ha_cd := hF a (Finset.mem_insert_self a s)
    have hs_cd := ContDiff.sum fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hfun : (fun y ↦ ∑ i ∈ insert a s, F i y) = fun y ↦ F a y + ∑ i ∈ s, F i y :=
      funext fun y ↦ Finset.sum_insert ha
    rw [hfun, multiPartialDeriv_add α ha_cd hs_cd x,
      ih α (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)) x, Finset.sum_insert ha]

private lemma multiPartialDeriv_laplacian {d n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (α : Fin n → Fin d) {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : ContDiff ℝ (n + 2 : ℕ) f) (x : EuclideanSpace ℝ (Fin d)) :
    multiPartialDeriv α (Δ f) x = Δ (multiPartialDeriv α f) x := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_cast; omega)
  have hf_n1 : ContDiff ℝ (n + 1 : ℕ) f := hf.of_le (by norm_cast; omega)
  have hf_lap : Δ f = fun y ↦ ∑ j : Fin d, coordPartial j (coordPartial j f) y :=
    funext fun y ↦ laplacian_eq_sum_coordPartial hf2 y
  have hcast : ((n + 2 : ℕ) : WithTop ℕ∞) = ((n + 1 : ℕ) : WithTop ℕ∞) + 1 := by norm_cast
  have hcast' : ((n + 2 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 + 1 := by norm_cast
  have hcd_j : ∀ j : Fin d, ContDiff ℝ n (coordPartial j (coordPartial j f)) := fun j ↦
    ((hf.of_le (by rw [hcast'])).coordPartial le_rfl j).coordPartial le_rfl j
  have hα_cd2 : ContDiff ℝ 2 (multiPartialDeriv α f) :=
    (show ContDiff ℝ ((2 : WithTop ℕ∞) + n) f by
      have hc : ((n + 2 : ℕ) : WithTop ℕ∞) = (2 : WithTop ℕ∞) + n := by norm_cast; omega
      exact hc ▸ hf).boxMultiPartialDeriv α
  rw [hf_lap, multiPartialDeriv_finSum Finset.univ α (fun j _ ↦ hcd_j j) x,
    laplacian_eq_sum_coordPartial hα_cd2 x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [multiPartialDeriv_coordPartial_comm α j ((hcast ▸ hf).coordPartial le_rfl j) x]
  exact congrArg (coordPartial j · x)
    (funext fun y ↦ multiPartialDeriv_coordPartial_comm α j hf_n1 y)

private lemma multiPartialDeriv_gradient {d n : ℕ} (α : Fin n → Fin d)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : ContDiff ℝ (n + 1 : ℕ) q)
    (x : EuclideanSpace ℝ (Fin d)) :
    multiPartialDeriv α (∇ q) x = ∇ (multiPartialDeriv α q) x := by
  have hgrad_cd : ContDiff ℝ n (∇ q) := hq.gradient_right (by norm_cast)
  ext i
  have hgc : ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ) y, ∇ g y i = coordPartial i g y := fun g y ↦ by
    rw [← show ⟪∇ g y, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = ∇ g y i from by
      rw [EuclideanSpace.inner_single_right]; simp, inner_gradient_left, coordPartial_apply]
  rw [multiPartialDeriv_euclidean_apply α hgrad_cd x i, hgc (multiPartialDeriv α q) x]
  rw [show (fun y ↦ ∇ q y i) = coordPartial i q from funext fun y ↦ hgc q y,
    multiPartialDeriv_coordPartial_comm α i hq x]

private lemma pointwiseDiv_multiPartialDeriv_eq_zero {d n : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiff ℝ (n + 1 : ℕ) u) (hdiv : ∀ y, TauCeti.PDE.pointwiseDiv u y = 0)
    (α : Fin n → Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.PDE.pointwiseDiv (multiPartialDeriv α u) x = 0 := by
  have hun : ContDiff ℝ n u := hu.of_le (by norm_cast; omega)
  have hcast : ((n + 1 : ℕ) : WithTop ℕ∞) = (1 : WithTop ℕ∞) + n := by norm_cast; omega
  have hα_cd : ContDiff ℝ 1 (multiPartialDeriv α u) := (hcast ▸ hu).boxMultiPartialDeriv α
  rw [pointwiseDiv_eq_sum_coordPartial (hα_cd.differentiable one_ne_zero x)]
  have hproj : ∀ i : Fin d, ContDiff ℝ (n + 1 : ℕ) (fun y ↦ u y i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu
  have hterm : ∀ i : Fin d, coordPartial i (fun y ↦ multiPartialDeriv α u y i) x =
      multiPartialDeriv α (coordPartial i (fun z ↦ u z i)) x := fun i ↦ by
    rw [show (fun y ↦ multiPartialDeriv α u y i) = multiPartialDeriv α (fun z ↦ u z i) from
      funext fun y ↦ multiPartialDeriv_euclidean_apply α hun y i,
      multiPartialDeriv_coordPartial_comm α i (hproj i) x]
  simp_rw [hterm]
  rw [← multiPartialDeriv_finSum Finset.univ α
    (fun i _ ↦ (hproj i).coordPartial (by norm_cast) i) x,
    show (fun y ↦ ∑ i : Fin d, coordPartial i (fun z ↦ u z i) y) = 0 from funext fun y ↦ by
      rw [← pointwiseDiv_eq_sum_coordPartial (hu.differentiable (by norm_cast) y),
        hdiv y, Pi.zero_apply],
    multiPartialDeriv_zero_fun]

private lemma timeDerivVec_eq_and_smooth_periodic {d : ℕ} {P : DimensionlessITT} {U : Set ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hsol : IsPeriodicITTSolutionOn d P U u p)
    {t : ℝ} (ht : t ∈ U) :
    timeDerivVec u t = fun y ↦ P.α₀ • u t y + P.Re_ν⁻¹ • Δ (u t) y -
      P.Re_β • (‖u t y‖ ^ 2 • u t y) - TauCeti.PDE.directionalConvection (u t) (u t) y -
      ∇ (p t) y := funext fun y ↦ by
  have := hsol.pde t ht y; abel_nf at this ⊢; rw [← this]; abel

private lemma sum_setIntegral_multiPartialDeriv_sq {d n : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ α : Fin n → Fin d, Continuous (multiPartialDeriv α g)) :
    ∑ α : Fin n → Fin d, ∫ x in unitPeriodicBox d, ‖multiPartialDeriv α g x‖ ^ 2 =
      unitSobolevEnergy n g := by
  have hsum : ∫ x in unitPeriodicBox d, ∑ α : Fin n → Fin d, ‖multiPartialDeriv α g x‖ ^ 2 =
      ∑ α : Fin n → Fin d, ∫ x in unitPeriodicBox d, ‖multiPartialDeriv α g x‖ ^ 2 :=
    integral_finsetSum Finset.univ fun α _ ↦ int_box ((hg α).norm.pow 2)
  rw [← hsum, unitSobolevEnergy_def, periodicSobolevEnergy_def, periodicBox_one]
  exact setIntegral_congr_fun (measurableSet_unitPeriodicBox d) fun x _ ↦
    (iteratedGradHSNormSq_def n g x).symm

private lemma abs_sum_setIntegral_inner_le_sqrt_mul_sqrt {d n : ℕ}
    {v w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : ContDiff ℝ n v) (hw : ContDiff ℝ n w) :
    |∑ α : Fin n → Fin d,
      ∫ x in unitPeriodicBox d, ⟪multiPartialDeriv α v x, multiPartialDeriv α w x⟫_ℝ| ≤
      Real.sqrt (unitSobolevEnergy n v) * Real.sqrt (unitSobolevEnergy n w) := by
  have hcd_cont : ∀ {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
      ContDiff ℝ n g → ∀ α : Fin n → Fin d, Continuous (multiPartialDeriv α g) := fun {g} hg α ↦
    ((show ContDiff ℝ ((0 : WithTop ℕ∞) + n) g by rwa [zero_add]).boxMultiPartialDeriv α).continuous
  have hvα := hcd_cont hv; have hwα := hcd_cont hw
  have heach : ∀ α : Fin n → Fin d,
      |∫ x in unitPeriodicBox d, ⟪multiPartialDeriv α v x, multiPartialDeriv α w x⟫_ℝ| ≤
        Real.sqrt (∫ x in unitPeriodicBox d, ‖multiPartialDeriv α v x‖ ^ 2) *
          Real.sqrt (∫ x in unitPeriodicBox d, ‖multiPartialDeriv α w x‖ ^ 2) := fun α ↦ by
    have hnorm : |∫ x in unitPeriodicBox d,
        ⟪multiPartialDeriv α v x, multiPartialDeriv α w x⟫_ℝ| ≤
        ∫ x in unitPeriodicBox d, ‖multiPartialDeriv α v x‖ * ‖multiPartialDeriv α w x‖ :=
      (Real.norm_eq_abs _).symm.trans_le ((norm_integral_le_integral_norm _).trans
        (setIntegral_mono_on (int_box ((hvα α).inner (hwα α))).norm
          (int_box ((hvα α).norm.mul (hwα α).norm)) (measurableSet_unitPeriodicBox d)
          fun x _ ↦ abs_real_inner_le_norm _ _))
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
      ((hvα α).norm.continuousOn.memLp_restrict_of_subset_isCompact (μ := volume)
        (isCompact_unitPeriodicBox d) (measurableSet_unitPeriodicBox d) Set.Subset.rfl 2)
      ((hwα α).norm.continuousOn.memLp_restrict_of_subset_isCompact (μ := volume)
        (isCompact_unitPeriodicBox d) (measurableSet_unitPeriodicBox d) Set.Subset.rfl 2)
    rw [← Real.sqrt_mul (setIntegral_nonneg (measurableSet_unitPeriodicBox d)
      fun _ _ ↦ sq_nonneg _)]
    exact hnorm.trans (Real.le_sqrt_of_sq_le hcs)
  have hsum_cs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n → Fin d))
    (fun α ↦ Real.sqrt (∫ x in unitPeriodicBox d, ‖multiPartialDeriv α v x‖ ^ 2))
    (fun α ↦ Real.sqrt (∫ x in unitPeriodicBox d, ‖multiPartialDeriv α w x‖ ^ 2))
  simp_rw [Real.sq_sqrt (setIntegral_nonneg (measurableSet_unitPeriodicBox d)
    fun _ _ ↦ sq_nonneg _)] at hsum_cs
  rw [sum_setIntegral_multiPartialDeriv_sq hvα, sum_setIntegral_multiPartialDeriv_sq hwα] at hsum_cs
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun α _ ↦ heach α).trans hsum_cs)

private lemma continuousOn_joint_multiPartialDeriv {d : ℕ} {P : DimensionlessITT} {U : Set ℝ}
    (hU : IsOpen U) {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hsol : IsPeriodicITTSolutionOn d P U u p)
    {T : ℝ} (hsub : Set.Icc 0 T ⊆ U) (n : ℕ) (α : Fin n → Fin d) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ multiPartialDeriv α (u q.1) q.2)
      (Set.Icc 0 T ×ˢ unitPeriodicBox d) := fun q hq ↦ by
  obtain ⟨hdt_c, hdt⟩ := hsol.u_time_diff n α
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hU q.1 (hsub hq.1)
  obtain ⟨M, hM⟩ := ((ProperSpace.isCompact_closedBall q.1 (r / 2)).prod
    (ProperSpace.isCompact_closedBall q.2 1)).exists_bound_of_continuousOn (hdt_c.mono (prod_mono
      ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hr_sub) (subset_univ _)))
  let M' := max M 1; have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨δ₁, hδ₁, hsp_at⟩ := Metric.continuousAt_iff.mp (((hsol.u_spatial_smooth q.1
    (hsub hq.1)).boxMultiPartialDeriv (m := ∞) α).continuous.continuousAt (x := q.2))
    (ε / 2) (half_pos hε)
  refine ⟨min (min (r / 2) 1) (min δ₁ (ε / 2 / M')),
    lt_min (lt_min (half_pos hr) zero_lt_one) (lt_min hδ₁ (div_pos (half_pos hε) hM')),
    fun {s} hs ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hs; rw [dist_eq_norm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (multiPartialDeriv α (u q.1) s.2) _).trans_lt
    ((add_lt_add (((convex_closedBall q.1 (r / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ ↦ (hdt τ (hr_sub (Metric.closedBall_subset_ball (half_lt_self hr) hτ))
        s.2).hasDerivWithinAt) (fun τ hτ ↦ (hM (τ, s.2) ⟨hτ, Metric.mem_closedBall.mpr
        (hs.2.le.trans ((min_le_left _ _).trans (min_le_right _ _)))⟩).trans (le_max_left M 1))
      (Metric.mem_closedBall_self (half_pos hr).le) (Metric.mem_closedBall.mpr (hs.1.le.trans
        ((min_le_left _ _).trans (min_le_left _ _))))).trans_lt (lt_of_lt_of_eq
          (mul_lt_mul_of_pos_left ((Real.norm_eq_abs _).trans_lt ((Real.dist_eq _ _).symm.trans_lt
            (hs.1.trans_le ((min_le_right _ _).trans (min_le_right _ _))))) hM')
          (mul_div_cancel₀ _ hM'.ne'))) (by simpa [dist_eq_norm] using hsp_at (hs.2.trans_le
            ((min_le_right _ _).trans (min_le_left _ _))))).trans_eq (add_halves ε))

private lemma continuousOn_sobolevH {d : ℕ} {P : DimensionlessITT} {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hsol : IsPeriodicITTSolutionOn d P U u p) (n : ℕ) :
    ContinuousOn (fun t ↦ sobolevH n (u t)) U := fun t ht ↦ by
  simpa only [sobolevH_def] using
    (hsol.hasDerivAt_unitSobolevEnergy hU ht n).continuousAt.continuousWithinAt

private lemma continuousOn_deriv_sobolevH {d : ℕ} {P : DimensionlessITT} {U : Set ℝ}
    (hU : IsOpen U) {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hsol : IsPeriodicITTSolutionOn d P U u p)
    {T : ℝ} (hsub : Set.Icc 0 T ⊆ U) (n : ℕ) :
    ContinuousOn (fun t ↦ deriv (fun τ ↦ sobolevH n (u τ)) t) (Set.Icc 0 T) := by
  have hterm : ∀ α : Fin n → Fin d, ContinuousOn (fun t ↦ ∫ x in unitPeriodicBox d,
      ⟪multiPartialDeriv α (u t) x, multiPartialDeriv α (timeDerivVec u t) x⟫_ℝ) (Icc 0 T) :=
    fun α ↦ by
      rcases lt_or_ge T 0 with hT | _
      · rw [Icc_eq_empty_of_lt hT]; exact continuousOn_empty _
      · have hj : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            ⟪multiPartialDeriv α (u q.1) q.2, multiPartialDeriv α (timeDerivVec u q.1) q.2⟫_ℝ)
            (Icc 0 T ×ˢ unitPeriodicBox d) :=
          ContinuousOn.inner (𝕜 := ℝ) (continuousOn_joint_multiPartialDeriv hU hsol hsub n α)
            ((hsol.u_time_diff n α).1.mono (prod_mono hsub (subset_univ _)))
        obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
          (isCompact_unitPeriodicBox d)).exists_bound_of_continuousOn hj
        exact MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ M)
          (fun t ht ↦ (((hsol.u_spatial_smooth t (hsub ht)).boxMultiPartialDeriv
            (m := ∞) α).continuous.inner ((hsol.u_time_diff n α).1.comp_continuous
            (continuous_const.prodMk continuous_id)
            fun _ ↦ ⟨hsub ht, mem_univ _⟩)).aestronglyMeasurable)
          (fun t ht ↦ (ae_restrict_iff' (measurableSet_unitPeriodicBox d)).mpr
            (Eventually.of_forall fun x hx ↦ hM (t, x) ⟨ht, hx⟩))
          (integrableOn_const (hs := (isCompact_unitPeriodicBox d).measure_lt_top.ne))
          ((ae_restrict_iff' (measurableSet_unitPeriodicBox d)).mpr
            (Eventually.of_forall fun x hx ↦ hj.comp (Continuous.prodMk_left x).continuousOn
              fun _ hτ ↦ ⟨hτ, hx⟩))
  have hsum : ∀ s : Finset (Fin n → Fin d), ContinuousOn (fun t ↦ ∑ α ∈ s,
      ∫ x in unitPeriodicBox d, ⟪multiPartialDeriv α (u t) x,
        multiPartialDeriv α (timeDerivVec u t) x⟫_ℝ) (Icc 0 T) := by
    classical
    exact Finset.induction (by simp [continuousOn_const]) fun a s ha ih ↦
      ((hterm a).fun_add ih).congr fun _ _ ↦ Finset.sum_insert ha
  refine ContinuousOn.congr ((hsum Finset.univ).const_mul 2) fun t ht ↦ ?_
  rw [show (fun τ ↦ sobolevH n (u τ)) = fun τ ↦ unitSobolevEnergy n (u τ) from
    funext fun _ ↦ sobolevH_def n _, (hsol.hasDerivAt_unitSobolevEnergy hU (hsub ht) n).deriv]

private lemma continuousOn_unitSupNorm_sq {d : ℕ} {P : DimensionlessITT} {U : Set ℝ}
    (hU : IsOpen U) {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hsol : IsPeriodicITTSolutionOn d P U u p)
    {T : ℝ} (hsub : Set.Icc 0 T ⊆ U) :
    ContinuousOn (fun t ↦ unitSupNorm (u t) ^ 2) (Set.Icc 0 T) := by
  have hcont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ u q.1 q.2)
      (Icc 0 T ×ˢ unitPeriodicBox d) :=
    (continuousOn_joint_multiPartialDeriv hU hsol hsub 0 default).congr fun _ _ ↦ by simp
  have huc := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    (isCompact_unitPeriodicBox d)).uniformContinuousOn_of_continuous hcont
  refine ContinuousOn.fun_pow (fun t ht ↦ Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_) 2
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun s hs hdist ↦ ?_⟩
  have hd : ∀ x ∈ unitPeriodicBox d, ‖u s x - u t x‖ < ε / 2 := fun x hx ↦ by
    simpa [dist_eq_norm] using hδ (s, x) ⟨hs, hx⟩ (t, x) ⟨ht, hx⟩
      (by simpa [Prod.dist_eq, max_eq_left] using hdist)
  have hbd : ∀ a b, b ∈ Icc 0 T → (∀ x ∈ unitPeriodicBox d, ‖u a x - u b x‖ < ε / 2) →
      unitSupNorm (u a) ≤ unitSupNorm (u b) + ε / 2 := fun a b hb hd' ↦ unitSupNorm_le
    fun x hx ↦ ((norm_le_norm_sub_add (u a x) (u b x)).trans (add_le_add (hd' x hx).le
      (norm_le_unitSupNorm (hsol.u_periodic b (hsub hb))
        (hsol.u_spatial_smooth b (hsub hb)).continuous x))).trans_eq (add_comm _ _)
  have := hbd s t ht hd; have := hbd t s hs fun x hx ↦ by simpa [norm_sub_rev] using hd x hx
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma rpow_neg_le_two_rpow {T a e S : ℝ} (hT : 0 < T) (hae : e ≤ a) (haS : a ≤ S) :
    T ^ (-a) ≤ T ^ (-e) + T ^ (-S) := by
  rcases le_or_gt T 1 with h1 | h1
  · linarith [Real.rpow_le_rpow_of_exponent_ge hT h1 (by linarith : -S ≤ -a),
      Real.rpow_nonneg hT.le (-e)]
  · linarith [Real.rpow_le_rpow_of_exponent_le h1.le (by linarith : -a ≤ -e),
      Real.rpow_nonneg hT.le (-S)]

private lemma rpow_neg_pair_le {T a b e S : ℝ} (hT : 0 < T) (ha1 : e ≤ a) (ha2 : a ≤ S)
    (hb1 : e ≤ b) (hb2 : b ≤ S) : T ^ (-a) + T ^ (-b) ≤ 2 * (T ^ (-e) + T ^ (-S)) :=
  (add_le_add (rpow_neg_le_two_rpow hT ha1 ha2) (rpow_neg_le_two_rpow hT hb1 hb2)).trans_eq
    (two_mul _).symm

private lemma rpow_add_div_le {a K T r : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K) (hT : 0 < T)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : (a + K / T) ^ r ≤ a ^ r + K ^ r * T ^ (-r) := by
  refine (Real.rpow_add_le_add_rpow ha (div_nonneg hK hT.le) hr0 hr1).trans_eq ?_
  rw [Real.div_rpow hK hT.le, div_eq_mul_inv (K ^ r), ← Real.rpow_neg hT.le]

private lemma rpow_two_transient_le {X A K T e S r : ℝ} (hX : 0 ≤ X) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hT : 0 < T) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hbd : X ≤ A + K * (T ^ (-e) + T ^ (-S))) :
    X ^ r ≤ A ^ r + K ^ r * (T ^ (-(r * e)) + T ^ (-(r * S))) := by
  have hs1 := (Real.rpow_le_rpow hX hbd hr0).trans
    (Real.rpow_add_le_add_rpow hA (mul_nonneg hK (by positivity)) hr0 hr1)
  have hs2 := Real.rpow_add_le_add_rpow (Real.rpow_nonneg hT.le (-e))
    (Real.rpow_nonneg hT.le (-S)) hr0 hr1
  rw [← Real.rpow_mul hT.le, ← Real.rpow_mul hT.le, show -e * r = -(r * e) by ring,
    show -S * r = -(r * S) by ring] at hs2
  rw [Real.mul_rpow hK (by positivity)] at hs1
  exact hs1.trans (add_le_add_right (mul_le_mul_of_nonneg_left hs2 (Real.rpow_nonneg hK r)) _)

private lemma limsup_timeAvg_rpow_transient {F : ℝ → ℝ} {M K e S : ℝ}
    (hnn : ∀ {T : ℝ}, 0 < T → 0 ≤ F T) (he : 0 < e) (hS : 0 < S)
    (hbd : ∀ {T : ℝ}, 0 < T → F T ≤ M + K * (T ^ (-e) + T ^ (-S))) :
    limsup F atTop ≤ M := by
  have hlim : Tendsto (fun T ↦ M + K * (T ^ (-e) + T ^ (-S))) atTop (𝓝 M) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add
      (((tendsto_rpow_neg_atTop he).add (tendsto_rpow_neg_atTop hS)).const_mul K)
  exact (limsup_le_limsup ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦ hbd hT)
    (isCoboundedUnder_le_of_eventually_le atTop ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦
      hnn hT)) hlim.isBoundedUnder_le).trans_eq hlim.limsup_eq

/-! ### 2. Higher-Order `H_n` Moser–Sobolev Inequalities -/

/-- Higher-order Moser–Sobolev differential inequality for `H_n` (`n \ge 1`) in
arbitrary dimension `d`. -/
theorem exists_sobolevH_deriv_le_moser {d n : ℕ} (hn : 1 ≤ n) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
        {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ},
        IsPeriodicITTSolutionOn d P U u p → ∀ {t : ℝ}, t ∈ U →
          (1 / 2 : ℝ) * deriv (fun τ ↦ sobolevH n (u τ)) t ≤
            P.α₀ * sobolevH n (u t) - P.Re_ν⁻¹ * sobolevH (n + 1) (u t) +
              C₁ * Real.sqrt (sobolevH (n + 1) (u t)) * Real.sqrt (sobolevH n (u t)) *
                unitSupNorm (u t) +
              C₂ * P.Re_β * sobolevH n (u t) * unitSupNorm (u t) ^ 2 := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := PeriodicBox.exists_convective_iteratedGrad_l2_bound (d := d) (n := n)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := PeriodicBox.exists_moser_cubic_bound (d := d) (m := d) hn
  refine ⟨C₁, hC₁_pos, C₂, hC₂_pos, fun {P U} hU {u p} hsol {t} ht ↦ ?_⟩
  have hu_p := hsol.u_periodic t ht; have hu_c := hsol.u_spatial_smooth t ht
  have hp_c := hsol.p_spatial_smooth t ht
  have hu_n : ContDiff ℝ n (u t) := hu_c.of_le (by simp)
  have hu_n1 : ContDiff ℝ (n + 1 : ℕ) (u t) := hu_c.of_le (by simp)
  have hu_n2 : ContDiff ℝ (n + 2 : ℕ) (u t) := hu_c.of_le (by simp)
  have hp_n1 : ContDiff ℝ (n + 1 : ℕ) (p t) := hp_c.of_le (by simp)
  have hΔ_c : ContDiff ℝ ∞ (Δ (u t)) :=
    (show Δ (u t) = fun x ↦ ∑ j : Fin d, coordPartial j (coordPartial j (u t)) x from
      funext fun x ↦ laplacian_eq_sum_coordPartial (hu_c.of_le (by simp)) x) ▸ ContDiff.sum
      fun j _ ↦ (hu_c.coordPartial (m := ∞) (by simp) j).coordPartial (by simp) j
  have hcub_c : ContDiff ℝ ∞ (fun y ↦ ‖u t y‖ ^ 2 • u t y) :=
    (show (fun y ↦ ‖u t y‖ ^ 2 • u t y) = fun y ↦ ⟪u t y, u t y⟫_ℝ • u t y from
      funext fun y ↦ by rw [real_inner_self_eq_norm_sq]) ▸ (hu_c.inner ℝ hu_c).smul hu_c
  have hconv_c : ContDiff ℝ ∞ (TauCeti.PDE.directionalConvection (u t) (u t)) :=
    (show TauCeti.PDE.directionalConvection (u t) (u t) = fun x ↦ fderiv ℝ (u t) x (u t x) from
      funext fun x ↦ TauCeti.PDE.directionalConvection_apply _ _ x) ▸
      (hu_c.fderiv_right (by simp)).clm_apply hu_c
  have hgrad_c : ContDiff ℝ ∞ (∇ (p t)) := hp_c.gradient_right (by simp)
  have hrhs := timeDerivVec_eq_and_smooth_periodic hsol ht
  have hcont_c : ∀ {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
      ContDiff ℝ ∞ g → ∀ α : Fin n → Fin d, Continuous (multiPartialDeriv α g) := fun {g} hg α ↦
    ((hg.of_le (by simp) : ContDiff ℝ ((0 : WithTop ℕ∞) + n) _).boxMultiPartialDeriv α).continuous
  have hcont_u := hcont_c hu_c
  have hsplit : ∀ α : Fin n → Fin d, ∀ x,
      ⟪multiPartialDeriv α (u t) x, multiPartialDeriv α (timeDerivVec u t) x⟫_ℝ =
        P.α₀ * ‖multiPartialDeriv α (u t) x‖ ^ 2 +
        P.Re_ν⁻¹ * ⟪multiPartialDeriv α (u t) x, multiPartialDeriv α (Δ (u t)) x⟫_ℝ -
        P.Re_β * ⟪multiPartialDeriv α (u t) x,
          multiPartialDeriv α (fun y ↦ ‖u t y‖ ^ 2 • u t y) x⟫_ℝ -
        ⟪multiPartialDeriv α (u t) x,
          multiPartialDeriv α (TauCeti.PDE.directionalConvection (u t) (u t)) x⟫_ℝ -
        ⟪multiPartialDeriv α (u t) x, multiPartialDeriv α (∇ (p t)) x⟫_ℝ := fun α x ↦ by
    have h1 := (hu_c.const_smul P.α₀).of_le (by simp : (n : WithTop ℕ∞) ≤ ∞)
    have h2 := (hΔ_c.const_smul P.Re_ν⁻¹).of_le (by simp : (n : WithTop ℕ∞) ≤ ∞)
    have h3 := (hcub_c.const_smul P.Re_β).of_le (by simp : (n : WithTop ℕ∞) ≤ ∞)
    rw [hrhs, multiPartialDeriv_sub α ((h1.add h2).sub h3 |>.sub (hconv_c.of_le (by simp)))
        (hgrad_c.of_le (by simp)) x,
      multiPartialDeriv_sub α ((h1.add h2).sub h3) (hconv_c.of_le (by simp)) x,
      multiPartialDeriv_sub α (h1.add h2) h3 x, multiPartialDeriv_add α h1 h2 x,
      multiPartialDeriv_const_smul, multiPartialDeriv_const_smul, multiPartialDeriv_const_smul]
    simp only [inner_sub_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hderiv : (1 / 2 : ℝ) * deriv (fun τ ↦ sobolevH n (u τ)) t =
      ∑ α : Fin n → Fin d, ∫ x in unitPeriodicBox d,
        ⟪multiPartialDeriv α (u t) x, multiPartialDeriv α (timeDerivVec u t) x⟫_ℝ := by
    rw [show (fun τ ↦ sobolevH n (u τ)) = fun τ ↦ unitSobolevEnergy n (u τ) from
      funext fun _ ↦ sobolevH_def n _, (hsol.hasDerivAt_unitSobolevEnergy hU ht n).deriv]; ring
  have heach : ∀ α : Fin n → Fin d, (∫ x in unitPeriodicBox d,
      ⟪multiPartialDeriv α (u t) x, multiPartialDeriv α (timeDerivVec u t) x⟫_ℝ) =
      P.α₀ * (∫ x in unitPeriodicBox d, ‖multiPartialDeriv α (u t) x‖ ^ 2) +
      P.Re_ν⁻¹ * (∫ x in unitPeriodicBox d,
        ⟪multiPartialDeriv α (u t) x, multiPartialDeriv α (Δ (u t)) x⟫_ℝ) -
      P.Re_β * (∫ x in unitPeriodicBox d,
        ⟪multiPartialDeriv α (u t) x, multiPartialDeriv α (fun y ↦ ‖u t y‖ ^ 2 • u t y) x⟫_ℝ) -
      (∫ x in unitPeriodicBox d, ⟪multiPartialDeriv α (u t) x,
        multiPartialDeriv α (TauCeti.PDE.directionalConvection (u t) (u t)) x⟫_ℝ) -
      (∫ x in unitPeriodicBox d,
        ⟪multiPartialDeriv α (u t) x, multiPartialDeriv α (∇ (p t)) x⟫_ℝ) := fun α ↦ by
    have hi1 : IntegrableOn (fun x ↦ P.α₀ * ‖multiPartialDeriv α (u t) x‖ ^ 2)
        (unitPeriodicBox d) volume := int_box (((hcont_u α).norm.pow 2).const_mul P.α₀)
    have hi2 : IntegrableOn
        (fun x ↦ P.Re_ν⁻¹ * ⟪multiPartialDeriv α (u t) x, multiPartialDeriv α (Δ (u t)) x⟫_ℝ)
        (unitPeriodicBox d) volume :=
      int_box (((hcont_u α).inner (𝕜 := ℝ) (hcont_c hΔ_c α)).const_mul P.Re_ν⁻¹)
    have hi3 : IntegrableOn (fun x ↦ P.Re_β * ⟪multiPartialDeriv α (u t) x,
        multiPartialDeriv α (fun y ↦ ‖u t y‖ ^ 2 • u t y) x⟫_ℝ) (unitPeriodicBox d) volume :=
      int_box (((hcont_u α).inner (𝕜 := ℝ) (hcont_c hcub_c α)).const_mul P.Re_β)
    have hi4 : IntegrableOn (fun x ↦ ⟪multiPartialDeriv α (u t) x,
        multiPartialDeriv α (TauCeti.PDE.directionalConvection (u t) (u t)) x⟫_ℝ)
        (unitPeriodicBox d) volume := int_box ((hcont_u α).inner (𝕜 := ℝ) (hcont_c hconv_c α))
    have hi5 : IntegrableOn
        (fun x ↦ ⟪multiPartialDeriv α (u t) x, multiPartialDeriv α (∇ (p t)) x⟫_ℝ)
        (unitPeriodicBox d) volume := int_box ((hcont_u α).inner (𝕜 := ℝ) (hcont_c hgrad_c α))
    have h12 := integral_add hi1 hi2
    have h123 := integral_sub (hi1.add hi2) hi3
    have h1234 := integral_sub ((hi1.add hi2).sub hi3) hi4
    have h12345 := integral_sub (((hi1.add hi2).sub hi3).sub hi4) hi5
    dsimp only [Pi.add_apply, Pi.sub_apply] at h12 h123 h1234 h12345
    simp_rw [hsplit α]
    rw [h12345, h1234, h123, h12, integral_const_mul, integral_const_mul, integral_const_mul]
  have hsum_eq : (∑ α : Fin n → Fin d, ∫ x in unitPeriodicBox d,
      ⟪multiPartialDeriv α (u t) x, multiPartialDeriv α (timeDerivVec u t) x⟫_ℝ) =
      P.α₀ * sobolevH n (u t) +
      P.Re_ν⁻¹ * (∑ α : Fin n → Fin d, ∫ x in unitPeriodicBox d,
        ⟪multiPartialDeriv α (u t) x, multiPartialDeriv α (Δ (u t)) x⟫_ℝ) -
      P.Re_β * (∑ α : Fin n → Fin d, ∫ x in unitPeriodicBox d,
        ⟪multiPartialDeriv α (u t) x, multiPartialDeriv α (fun y ↦ ‖u t y‖ ^ 2 • u t y) x⟫_ℝ) -
      (∑ α : Fin n → Fin d, ∫ x in unitPeriodicBox d, ⟪multiPartialDeriv α (u t) x,
        multiPartialDeriv α (TauCeti.PDE.directionalConvection (u t) (u t)) x⟫_ℝ) -
      (∑ α : Fin n → Fin d, ∫ x in unitPeriodicBox d,
        ⟪multiPartialDeriv α (u t) x, multiPartialDeriv α (∇ (p t)) x⟫_ℝ) := by
    simp_rw [heach, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_setIntegral_multiPartialDeriv_sq hcont_u, ← sobolevH_apply]
  have hlap : (∑ α : Fin n → Fin d, ∫ x in unitPeriodicBox d,
      ⟪multiPartialDeriv α (u t) x, multiPartialDeriv α (Δ (u t)) x⟫_ℝ) =
      -sobolevH (n + 1) (u t) := by
    have hΔ_pt : ∀ α : Fin n → Fin d, ∀ x,
        ⟪multiPartialDeriv α (u t) x, multiPartialDeriv α (Δ (u t)) x⟫_ℝ =
        ⟪multiPartialDeriv α (u t) x, Δ (multiPartialDeriv α (u t)) x⟫_ℝ :=
      fun α x ↦ by rw [multiPartialDeriv_laplacian α hu_n2 x]
    have hlap_int : (∑ α : Fin n → Fin d, ∫ x in unitPeriodicBox d,
        ⟪multiPartialDeriv α (u t) x, Δ (multiPartialDeriv α (u t)) x⟫_ℝ) =
        ∫ x in unitPeriodicBox d, ∑ α : Fin n → Fin d,
          ⟪multiPartialDeriv α (u t) x, Δ (multiPartialDeriv α (u t)) x⟫_ℝ :=
      (integral_finsetSum Finset.univ fun α _ ↦ int_box (((hcont_u α).inner (𝕜 := ℝ)
        (hcont_c hΔ_c α)).congr fun x ↦ by rw [multiPartialDeriv_laplacian α hu_n2 x])).symm
    simp_rw [hΔ_pt]; rw [hlap_int]
    have h := setIntegral_multiPartialDeriv_inner_laplacian_periodicBox zero_lt_one n hu_p hu_n2
    rw [periodicBox_one, periodicSobolevEnergy_one, ← sobolevH_apply] at h; linarith
  have hgrad : (∑ α : Fin n → Fin d, ∫ x in unitPeriodicBox d,
      ⟪multiPartialDeriv α (u t) x, multiPartialDeriv α (∇ (p t)) x⟫_ℝ) = 0 :=
    Finset.sum_eq_zero fun α _ ↦ by
      have hcast1 : ((n + 1 : ℕ) : WithTop ℕ∞) = (1 : WithTop ℕ∞) + n := by norm_cast; omega
      have h1 := setIntegral_inner_gradient_periodicBox_eq_zero zero_lt_one
        ((hsol.p_periodic t ht).multiPartialDeriv α) (hu_p.multiPartialDeriv α)
        ((hcast1 ▸ hp_n1).boxMultiPartialDeriv α) ((hcast1 ▸ hu_n1).boxMultiPartialDeriv α)
        (pointwiseDiv_multiPartialDeriv_eq_zero hu_n1 (hsol.div_free t ht) α)
      rw [periodicBox_one] at h1
      exact (setIntegral_congr_fun (measurableSet_unitPeriodicBox d) fun x _ ↦ by
        rw [multiPartialDeriv_gradient α hp_n1 x, real_inner_comm]).trans h1
  have hcub := (abs_le.mp (abs_sum_setIntegral_inner_le_sqrt_mul_sqrt hu_n
    (hcub_c.of_le (by simp)))).1
  have hconv := (abs_le.mp (abs_sum_setIntegral_inner_le_sqrt_mul_sqrt hu_n
    (hconv_c.of_le (by simp)))).1
  have hcub_bd := mul_le_mul_of_nonneg_left (hC₂ (u t) hu_p hu_n)
    (Real.sqrt_nonneg (unitSobolevEnergy n (u t)))
  have hconv_bd := mul_le_mul_of_nonneg_left (hC₁ (u t) hu_p hu_n1)
    (Real.sqrt_nonneg (unitSobolevEnergy n (u t)))
  have hsqrt_sq : Real.sqrt (unitSobolevEnergy n (u t)) * Real.sqrt (unitSobolevEnergy n (u t)) =
      sobolevH n (u t) := by rw [← sobolevH_apply, Real.mul_self_sqrt (sobolevH_nonneg n (u t))]
  have hcub_final : -P.Re_β * (∑ α : Fin n → Fin d, ∫ x in unitPeriodicBox d,
      ⟪multiPartialDeriv α (u t) x, multiPartialDeriv α (fun y ↦ ‖u t y‖ ^ 2 • u t y) x⟫_ℝ) ≤
      C₂ * P.Re_β * sobolevH n (u t) * unitSupNorm (u t) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (by linarith : -(∑ α : Fin n → Fin d,
      ∫ x in unitPeriodicBox d, ⟪multiPartialDeriv α (u t) x,
        multiPartialDeriv α (fun y ↦ ‖u t y‖ ^ 2 • u t y) x⟫_ℝ) ≤
      Real.sqrt (unitSobolevEnergy n (u t)) *
        Real.sqrt (unitSobolevEnergy n (fun x ↦ ‖u t x‖ ^ 2 • u t x))) P.Re_β_pos.le
    calc -P.Re_β * _ = P.Re_β * (-(∑ α : Fin n → Fin d, ∫ x in unitPeriodicBox d,
          ⟪multiPartialDeriv α (u t) x,
            multiPartialDeriv α (fun y ↦ ‖u t y‖ ^ 2 • u t y) x⟫_ℝ)) := by ring
      _ ≤ P.Re_β * (Real.sqrt (unitSobolevEnergy n (u t)) *
            (C₂ * unitSupNorm (u t) ^ 2 * Real.sqrt (unitSobolevEnergy n (u t)))) :=
          h1.trans (mul_le_mul_of_nonneg_left hcub_bd P.Re_β_pos.le)
      _ = C₂ * P.Re_β * sobolevH n (u t) * unitSupNorm (u t) ^ 2 := by
          rw [← mul_assoc (Real.sqrt _), mul_comm (Real.sqrt _) (C₂ * unitSupNorm (u t) ^ 2),
            mul_assoc (C₂ * _), hsqrt_sq]; ring
  have hconv_final : -(∑ α : Fin n → Fin d, ∫ x in unitPeriodicBox d,
      ⟪multiPartialDeriv α (u t) x,
        multiPartialDeriv α (TauCeti.PDE.directionalConvection (u t) (u t)) x⟫_ℝ) ≤
      C₁ * Real.sqrt (sobolevH (n + 1) (u t)) * Real.sqrt (sobolevH n (u t)) *
        unitSupNorm (u t) := by
    have hr : Real.sqrt (unitSobolevEnergy n (u t)) *
        (C₁ * unitSupNorm (u t) * Real.sqrt (unitSobolevEnergy (n + 1) (u t))) =
        C₁ * Real.sqrt (sobolevH (n + 1) (u t)) * Real.sqrt (sobolevH n (u t)) *
          unitSupNorm (u t) := by simp only [sobolevH_apply]; ring
    linarith [hconv, hconv_bd, hr]
  rw [hderiv, hsum_eq, hlap, hgrad] at *
  have hneg_lap : P.Re_ν⁻¹ * -sobolevH (n + 1) (u t) = -(P.Re_ν⁻¹ * sobolevH (n + 1) (u t)) := by
    ring
  have hneg_cub : -P.Re_β * (∑ α : Fin n → Fin d, ∫ x in unitPeriodicBox d,
      ⟪multiPartialDeriv α (u t) x,
        multiPartialDeriv α (fun y ↦ ‖u t y‖ ^ 2 • u t y) x⟫_ℝ) =
      -(P.Re_β * (∑ α : Fin n → Fin d, ∫ x in unitPeriodicBox d,
        ⟪multiPartialDeriv α (u t) x,
          multiPartialDeriv α (fun y ↦ ‖u t y‖ ^ 2 • u t y) x⟫_ℝ)) := by ring
  linarith

/-- Absorbed higher-order Sobolev differential inequality for `H_n` (`n \ge 1`) in
arbitrary dimension `d`. -/
theorem exists_sobolevH_deriv_le {d n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
        {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ},
        IsPeriodicITTSolutionOn d P U u p → ∀ {t : ℝ}, t ∈ U →
          (1 / 2 : ℝ) * deriv (fun τ ↦ sobolevH n (u τ)) t ≤
            P.α₀ * sobolevH n (u t) - (1 / 2 : ℝ) * P.Re_ν⁻¹ * sobolevH (n + 1) (u t) +
              C * (P.Re_β + P.Re_ν) * sobolevH n (u t) * unitSupNorm (u t) ^ 2 := by
  obtain ⟨C₁, hC₁_pos, C₂, hC₂_pos, hM⟩ := exists_sobolevH_deriv_le_moser (d := d) hn
  refine ⟨max ((1 / 2 : ℝ) * C₁ ^ 2) C₂, lt_of_lt_of_le hC₂_pos (le_max_right _ _),
    fun {P U} hU {u p} hsol {t} ht ↦ ?_⟩
  have hmoser := hM hU hsol ht
  have hHn := sobolevH_nonneg n (u t); have hHn1 := sobolevH_nonneg (n + 1) (u t)
  have hsup := unitSupNorm_nonneg (u t); have hν := P.Re_ν_pos; have hν0 := hν.ne'
  have h2m := two_mul_le_add_sq
    (Real.sqrt ((1 / 2 : ℝ) * P.Re_ν⁻¹ * sobolevH (n + 1) (u t)))
    (Real.sqrt ((1 / 2 : ℝ) * C₁ ^ 2 * P.Re_ν * sobolevH n (u t) * unitSupNorm (u t) ^ 2))
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), mul_assoc 2,
    ← Real.sqrt_mul (by positivity), show (1 / 2 : ℝ) * P.Re_ν⁻¹ * sobolevH (n + 1) (u t) *
      ((1 / 2 : ℝ) * C₁ ^ 2 * P.Re_ν * sobolevH n (u t) * unitSupNorm (u t) ^ 2) =
      (1 / 2 : ℝ) ^ 2 * C₁ ^ 2 * sobolevH (n + 1) (u t) * sobolevH n (u t) *
        unitSupNorm (u t) ^ 2 by field_simp,
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2),
    Real.sqrt_sq hC₁_pos.le, Real.sqrt_sq hsup] at h2m
  have hC1_le : (1 / 2 : ℝ) * C₁ ^ 2 ≤ max ((1 / 2 : ℝ) * C₁ ^ 2) C₂ := le_max_left _ _
  have hC2_le : C₂ ≤ max ((1 / 2 : ℝ) * C₁ ^ 2) C₂ := le_max_right _ _
  have hcomb : ((1 / 2 : ℝ) * C₁ ^ 2 * P.Re_ν + C₂ * P.Re_β) * sobolevH n (u t) *
      unitSupNorm (u t) ^ 2 ≤ max ((1 / 2 : ℝ) * C₁ ^ 2) C₂ * (P.Re_β + P.Re_ν) *
        sobolevH n (u t) * unitSupNorm (u t) ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith [P.Re_β_pos]) hHn)
      (sq_nonneg _)
  linarith

/-! ### 3. `P_{n,1} = H_n^{1/n}` and 2D Ratio Bounds (`\label{P1a}`, `\label{pn3}`–`\label{pn4}`) -/

/-- Exact 2D identity `P_{n,1}(u) = H_n(u)^{1/n}` for `n \ge 1`. -/
theorem planarNormP_one_eq_sobolevH_rpow {n : ℕ} (hn : 1 ≤ n)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    planarNormP n 1 u = sobolevH n u ^ (1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsc : scalingExponent n 1 2 = 1 / (n : ℝ) := by
    rw [scalingExponent_two, one_mul, add_sub_cancel_right, div_eq_div_iff hn_pos.ne' hn_pos.ne']
  have hl2 : unitLpNorm (2 * 1) (iteratedGradHSNorm n u) = sobolevH n u ^ (1 / 2 : ℝ) := by
    rw [mul_one, ← Real.sqrt_sq (unitLpNorm_nonneg 2 (iteratedGradHSNorm n u)),
      unitLpNorm_two_iteratedGradHSNorm_sq, ← sobolevH_apply, Real.sqrt_eq_rpow]
  rw [planarNormP_apply, hsc, hl2, ← Real.rpow_mul (sobolevH_nonneg n u)]; congr 1; ring

private lemma timeAvg_sobolevH_succ_div_add_core {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
        IsPeriodicITTSolutionOn 2 P U u p → ∀ {T η : ℝ}, 0 < T → 0 ≤ η → Set.Icc 0 T ⊆ U →
          (∀ t ∈ Set.Icc 0 T, 0 < sobolevH n (u t) + η) →
          timeAvg T (fun t ↦ sobolevH (n + 1) (u t) / (sobolevH n (u t) + η)) ≤
            2 * P.α₀ * P.Re_ν +
              C * P.Re_ν * (P.Re_β + P.Re_ν) * timeAvg T (fun t ↦ unitSupNorm (u t) ^ 2) +
              P.Re_ν / T * Real.log ((sobolevH n (u 0) + η) / (sobolevH n (u T) + η)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_sobolevH_deriv_le (d := 2) hn
  refine ⟨2 * C₀, by positivity, fun {P U} hU {u p} hsol {T η} hT hη hsub hden ↦ ?_⟩
  have hHn_c := (continuousOn_sobolevH hU hsol n).mono hsub
  have hHn1_c := (continuousOn_sobolevH hU hsol (n + 1)).mono hsub
  have hd_c := continuousOn_deriv_sobolevH hU hsol hsub n
  have hsup_c := continuousOn_unitSupNorm_sq hU hsol hsub
  have hi_div : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 T) →
      IntervalIntegrable (fun t ↦ f t / (sobolevH n (u t) + η)) volume 0 T := fun hf ↦
    (hf.div (hHn_c.fun_add (continuousOn_const (c := η))) fun t ht ↦
      (hden t ht).ne').intervalIntegrable_of_Icc (μ := volume) hT.le
  have hlog_deriv : ∀ t ∈ Icc 0 T, HasDerivAt (fun τ ↦ Real.log (sobolevH n (u τ) + η))
      (deriv (fun τ ↦ sobolevH n (u τ)) t / (sobolevH n (u t) + η)) t := fun t ht ↦ by
    have hd := hsol.hasDerivAt_unitSobolevEnergy hU (hsub ht) n
    have hdn : HasDerivAt (fun τ ↦ sobolevH n (u τ)) (deriv (fun τ ↦ sobolevH n (u τ)) t) t := by
      rw [show (fun τ ↦ sobolevH n (u τ)) = fun τ ↦ unitSobolevEnergy n (u τ) from
        funext fun _ ↦ sobolevH_def n _]; rw [hd.deriv]; exact hd
    exact (hdn.add_const η).log (hden t ht).ne'
  have hi_c : IntervalIntegrable (fun _ ↦ P.α₀) volume 0 T := intervalIntegrable_const
  have hi_l := (hi_div hHn1_c).const_mul ((1 / 2 : ℝ) * P.Re_ν⁻¹)
  have hi_sup := (hsup_c.intervalIntegrable_of_Icc (μ := volume) hT.le).const_mul
    (C₀ * (P.Re_β + P.Re_ν))
  have hi_d := (hi_div hd_c).const_mul (-(1 / 2 : ℝ))
  have hmono := timeAvg_mono hT hi_l ((hi_c.add hi_sup).add hi_d) fun t ht ↦ by
    have hdiv := div_le_div_of_nonneg_right (hC₀ hU hsol (hsub ht)) (hden t ht).le
    have hle1 : sobolevH n (u t) / (sobolevH n (u t) + η) ≤ 1 :=
      (div_le_one (hden t ht)).mpr (by linarith)
    have h1 := mul_le_mul_of_nonneg_left hle1 P.α₀_pos.le
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle1
      (sq_nonneg (unitSupNorm (u t)))) (mul_nonneg hC₀_pos.le (add_pos P.Re_β_pos P.Re_ν_pos).le)
    linarith [show (1 / 2 * deriv (fun τ ↦ sobolevH n (u τ)) t) / (sobolevH n (u t) + η) =
        -(-(1 / 2) * (deriv (fun τ ↦ sobolevH n (u τ)) t / (sobolevH n (u t) + η))) by ring,
      show (P.α₀ * sobolevH n (u t) - 1 / 2 * P.Re_ν⁻¹ * sobolevH (n + 1) (u t) +
        C₀ * (P.Re_β + P.Re_ν) * sobolevH n (u t) * unitSupNorm (u t) ^ 2) /
          (sobolevH n (u t) + η) =
        P.α₀ * (sobolevH n (u t) / (sobolevH n (u t) + η)) -
          1 / 2 * P.Re_ν⁻¹ * (sobolevH (n + 1) (u t) / (sobolevH n (u t) + η)) +
          C₀ * (P.Re_β + P.Re_ν) * (sobolevH n (u t) / (sobolevH n (u t) + η)) *
            unitSupNorm (u t) ^ 2 by ring]
  rw [timeAvg_const_mul, timeAvg_add (hi_c.add hi_sup) hi_d, timeAvg_add hi_c hi_sup,
    timeAvg_const hT.ne', timeAvg_const_mul, timeAvg_const_mul,
    timeAvg_deriv hT hlog_deriv (hi_div hd_c)] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono (mul_pos zero_lt_two P.Re_ν_pos).le
  have hν0 := P.Re_ν_pos.ne'
  rw [show Real.log (sobolevH n (u T) + η) - Real.log (sobolevH n (u 0) + η) =
      -Real.log ((sobolevH n (u 0) + η) / (sobolevH n (u T) + η)) by
    rw [Real.log_div (hden 0 ⟨le_rfl, hT.le⟩).ne' (hden T ⟨hT.le, le_rfl⟩).ne']; ring] at hmul
  exact (by field_simp : 2 * P.Re_ν * (1 / 2 * P.Re_ν⁻¹ *
      timeAvg T (fun t ↦ sobolevH (n + 1) (u t) / (sobolevH n (u t) + η))) =
      timeAvg T (fun t ↦ sobolevH (n + 1) (u t) / (sobolevH n (u t) + η))).symm.trans_le
    (hmul.trans_eq (by ring))

/-- Finite-horizon platform-regularized higher-order ratio bound (`\label{pn3}`, `\eta > 0`). -/
theorem exists_timeAvg_sobolevH_succ_div_add_le {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
        IsPeriodicITTSolutionOn 2 P U u p → ∀ {T η : ℝ}, 0 < T → 0 < η → Set.Icc 0 T ⊆ U →
          timeAvg T (fun t ↦ sobolevH (n + 1) (u t) / (sobolevH n (u t) + η)) ≤
            2 * P.α₀ * P.Re_ν +
              C * P.Re_ν * (P.Re_β + P.Re_ν) * timeAvg T (fun t ↦ unitSupNorm (u t) ^ 2) +
              P.Re_ν / T * Real.log ((sobolevH n (u 0) + η) / η) := by
  obtain ⟨C, hC_pos, hC⟩ := timeAvg_sobolevH_succ_div_add_core hn
  refine ⟨C, hC_pos, fun {P U} hU {u p} hsol {T η} hT hη hsub ↦ ?_⟩
  have hden : ∀ t ∈ Icc 0 T, 0 < sobolevH n (u t) + η :=
    fun t _ ↦ add_pos_of_nonneg_of_pos (sobolevH_nonneg n (u t)) hη
  have hlog : Real.log ((sobolevH n (u 0) + η) / (sobolevH n (u T) + η)) ≤
      Real.log ((sobolevH n (u 0) + η) / η) :=
    Real.log_le_log (div_pos (hden 0 ⟨le_rfl, hT.le⟩) (hden T ⟨hT.le, le_rfl⟩))
      (div_le_div_of_nonneg_left (hden 0 ⟨le_rfl, hT.le⟩).le hη
        (le_add_of_nonneg_left (sobolevH_nonneg n (u T))))
  linarith [hC hU hsol hT hη.le hsub hden,
    mul_le_mul_of_nonneg_left hlog (div_pos P.Re_ν_pos hT).le]

/-- Unshifted finite-horizon higher-order ratio bound when `H_n(u(t)) > 0` on `[0, T]`. -/
theorem exists_timeAvg_sobolevH_succ_div_le {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
        IsPeriodicITTSolutionOn 2 P U u p → ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
          (∀ t ∈ Set.Icc 0 T, 0 < sobolevH n (u t)) →
          timeAvg T (fun t ↦ sobolevH (n + 1) (u t) / sobolevH n (u t)) ≤
            2 * P.α₀ * P.Re_ν +
              C * P.Re_ν * (P.Re_β + P.Re_ν) * timeAvg T (fun t ↦ unitSupNorm (u t) ^ 2) +
              P.Re_ν / T * Real.log (sobolevH n (u 0) / sobolevH n (u T)) := by
  obtain ⟨C, hC_pos, hC⟩ := timeAvg_sobolevH_succ_div_add_core hn
  exact ⟨C, hC_pos, fun {P U} hU {u p} hsol {T} hT hsub hpos ↦ by
    simpa only [add_zero] using hC hU hsol hT le_rfl hsub fun t ht ↦ by simpa using hpos t ht⟩

private lemma unitSupNorm_sq_finite_bound :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
        IsPeriodicITTSolutionOn 2 P U u p → ∃ K ≥ 0, ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
          timeAvg T (fun t ↦ unitSupNorm (u t) ^ 2) ≤
            C * max (P.α₀ * P.Re_ν) 1 * P.activityParam +
              K * (T ^ (-(1 / 3 : ℝ)) + T ^ (-1 : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_timeAvg_unitSupNorm_sq_two_le
  refine ⟨2 * C₀, by positivity, fun {P U} hU {u p} hsol ↦ ?_⟩
  have hα := P.α₀_pos; have hν := P.Re_ν_pos; have hA := P.activityParam_pos; have hβ := P.Re_β_pos
  let α₁ := P.α₀ * P.Re_ν * Real.sqrt P.activityParam
  let K₁ := P.α₀ * P.Re_ν ^ 2 * sobolevH 0 (u 0) + P.Re_ν * sobolevH 1 (u 0) / 2
  let K₀ := sobolevH 0 (u 0) / P.Re_β
  have hK₁ : 0 ≤ K₁ := by
    have := sobolevH_nonneg 0 (u 0); have := sobolevH_nonneg 1 (u 0); positivity
  have hK₀ : 0 ≤ K₀ := div_nonneg (sobolevH_nonneg 0 (u 0)) hβ.le
  let K : ℝ := C₀ * (α₁ ^ (2 / 3 : ℝ) * K₀ ^ (1 / 3 : ℝ) +
    K₁ ^ (1 / 3 : ℝ) * (P.activityParam ^ 2) ^ (1 / 3 : ℝ) +
    K₁ ^ (1 / 3 : ℝ) * K₀ ^ (1 / 3 : ℝ) + K₀ ^ (1 / 2 : ℝ))
  refine ⟨K, by dsimp [K]; positivity, fun {T} hT hsub ↦ ?_⟩
  have hbd := hC₀ hU hsol hT hsub
  have h1 : (α₁ + Real.sqrt (K₁ / T)) ^ (2 / 3 : ℝ) ≤
      α₁ ^ (2 / 3 : ℝ) + K₁ ^ (1 / 3 : ℝ) * T ^ (-(1 / 3 : ℝ)) := by
    refine (Real.rpow_add_le_add_rpow (by dsimp [α₁]; positivity)
      (Real.sqrt_nonneg _) (by norm_num) (by norm_num)).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (div_nonneg hK₁ hT.le),
      show (1 / 2 : ℝ) * (2 / 3) = 1 / 3 by norm_num, Real.div_rpow hK₁ hT.le,
      div_eq_mul_inv (K₁ ^ _), ← Real.rpow_neg hT.le]
  have h2 := rpow_add_div_le (sq_nonneg P.activityParam) hK₀ hT (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num)
  have h3 : (P.activityParam ^ 2 + K₀ / T) ^ (1 / 2 : ℝ) ≤
      P.activityParam + K₀ ^ (1 / 2 : ℝ) * T ^ (-(1 / 2 : ℝ)) := by
    refine (rpow_add_div_le (sq_nonneg P.activityParam) hK₀ hT
      (by norm_num) (by norm_num)).trans_eq ?_
    rw [← Real.rpow_natCast P.activityParam 2, ← Real.rpow_mul hA.le,
      show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
  have hmain_eq : α₁ ^ (2 / 3 : ℝ) * (P.activityParam ^ 2) ^ (1 / 3 : ℝ) =
      P.activityParam * (P.α₀ * P.Re_ν) ^ (2 / 3 : ℝ) := by
    dsimp [α₁]
    rw [Real.mul_rpow (mul_pos hα hν).le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hA.le, ← Real.rpow_natCast P.activityParam 2, ← Real.rpow_mul hA.le,
      mul_assoc, mul_comm (P.activityParam ^ _), ← mul_assoc, mul_assoc ((P.α₀ * P.Re_ν) ^ _),
      ← Real.rpow_add hA]; norm_num; ring
  have hmax : P.activityParam * (P.α₀ * P.Re_ν) ^ (2 / 3 : ℝ) + P.activityParam ≤
      2 * max (P.α₀ * P.Re_ν) 1 * P.activityParam := by
    have hbd1 : (P.α₀ * P.Re_ν) ^ (2 / 3 : ℝ) + 1 ≤ 2 * max (P.α₀ * P.Re_ν) 1 := by
      rcases le_total (P.α₀ * P.Re_ν) 1 with hle | hle
      · linarith [Real.rpow_le_one (mul_pos hα hν).le hle (by norm_num : (0 : ℝ) ≤ 2 / 3),
          le_max_right (P.α₀ * P.Re_ν) 1]
      · linarith [(Real.rpow_le_rpow_of_exponent_le hle (by norm_num : (2 / 3 : ℝ) ≤ 1)).trans_eq
          (Real.rpow_one _), le_max_left (P.α₀ * P.Re_ν) 1, le_max_right (P.α₀ * P.Re_ν) 1]
    nlinarith [hA.le]
  have ht13 := rpow_neg_le_two_rpow hT (le_refl (1 / 3 : ℝ)) (by norm_num : (1 / 3 : ℝ) ≤ 1)
  have ht23 : T ^ (-(1 / 3 : ℝ)) * T ^ (-(1 / 3 : ℝ)) ≤ T ^ (-(1 / 3 : ℝ)) + T ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hT, show -(1 / 3 : ℝ) + -(1 / 3) = -(2 / 3 : ℝ) by norm_num]
    exact rpow_neg_le_two_rpow hT (by norm_num) (by norm_num)
  have ht12 := rpow_neg_le_two_rpow hT (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hmul := mul_le_mul h1 h2 (by positivity) (by dsimp [α₁]; positivity)
  have htr1 : α₁ ^ (2 / 3 : ℝ) * (K₀ ^ (1 / 3 : ℝ) * T ^ (-(1 / 3 : ℝ))) ≤
      (α₁ ^ (2 / 3 : ℝ) * K₀ ^ (1 / 3 : ℝ)) * (T ^ (-(1 / 3 : ℝ)) + T ^ (-1 : ℝ)) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left ht13 (by positivity)
  have htr2 : K₁ ^ (1 / 3 : ℝ) * T ^ (-(1 / 3 : ℝ)) * (P.activityParam ^ 2) ^ (1 / 3 : ℝ) ≤
      (K₁ ^ (1 / 3 : ℝ) * (P.activityParam ^ 2) ^ (1 / 3 : ℝ)) *
        (T ^ (-(1 / 3 : ℝ)) + T ^ (-1 : ℝ)) := by
    rw [mul_right_comm]; exact mul_le_mul_of_nonneg_left ht13 (by positivity)
  have htr3 : K₁ ^ (1 / 3 : ℝ) * T ^ (-(1 / 3 : ℝ)) * (K₀ ^ (1 / 3 : ℝ) * T ^ (-(1 / 3 : ℝ))) ≤
      (K₁ ^ (1 / 3 : ℝ) * K₀ ^ (1 / 3 : ℝ)) * (T ^ (-(1 / 3 : ℝ)) + T ^ (-1 : ℝ)) := by
    calc _ = (K₁ ^ (1 / 3 : ℝ) * K₀ ^ (1 / 3 : ℝ)) * (T ^ (-(1 / 3 : ℝ)) * T ^ (-(1 / 3 : ℝ))) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht23 (by positivity)
  have htr4 := mul_le_mul_of_nonneg_left ht12 (Real.rpow_nonneg hK₀ (1 / 2 : ℝ))
  have hK_eq : K / C₀ = α₁ ^ (2 / 3 : ℝ) * K₀ ^ (1 / 3 : ℝ) +
      K₁ ^ (1 / 3 : ℝ) * (P.activityParam ^ 2) ^ (1 / 3 : ℝ) +
      K₁ ^ (1 / 3 : ℝ) * K₀ ^ (1 / 3 : ℝ) + K₀ ^ (1 / 2 : ℝ) := by
    dsimp [K]; field_simp [hC₀_pos.ne']
  have hprod : (α₁ + Real.sqrt (K₁ / T)) ^ (2 / 3 : ℝ) *
      (P.activityParam ^ 2 + K₀ / T) ^ (1 / 3 : ℝ) +
      (P.activityParam ^ 2 + K₀ / T) ^ (1 / 2 : ℝ) ≤
      2 * max (P.α₀ * P.Re_ν) 1 * P.activityParam +
        (K / C₀) * (T ^ (-(1 / 3 : ℝ)) + T ^ (-1 : ℝ)) := by
    rw [hK_eq]; linarith
  dsimp only [α₁, K₁, K₀] at hprod; simp_rw [div_div] at hprod
  have hfin := hbd.trans (mul_le_mul_of_nonneg_left hprod hC₀_pos.le)
  rw [mul_add, ← mul_assoc C₀ (K / C₀), mul_div_cancel₀ K hC₀_pos.ne'] at hfin
  exact hfin.trans_eq (by ring)

private lemma timeAvg_sobolevH_succ_div_add_finite_le {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
        IsPeriodicITTSolutionOn 2 P U u p → ∀ {η : ℝ}, 0 < η →
          ∃ K ≥ 0, ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
            timeAvg T (fun t ↦ sobolevH (n + 1) (u t) / (sobolevH n (u t) + η)) ≤
              2 * P.α₀ * P.Re_ν +
                C * P.Re_ν * (P.Re_β + P.Re_ν) * max (P.α₀ * P.Re_ν) 1 * P.activityParam +
                K * (T ^ (-(1 / 3 : ℝ)) + T ^ (-1 : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_timeAvg_sobolevH_succ_div_add_le hn
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := unitSupNorm_sq_finite_bound
  refine ⟨C₁ * C₂, by positivity, fun {P U} hU {u p} hsol {η} hη ↦ ?_⟩
  obtain ⟨K₂, hK₂_nn, hK₂⟩ := hC₂ hU hsol
  let Klog := max (P.Re_ν * Real.log ((sobolevH n (u 0) + η) / η)) 0
  let K := C₁ * P.Re_ν * (P.Re_β + P.Re_ν) * K₂ + Klog
  refine ⟨K, by have := P.Re_ν_pos; have := P.Re_β_pos; dsimp [K, Klog]; positivity,
    fun {T} hT hsub ↦ ?_⟩
  have h1 := hC₁ hU hsol hT hη hsub; have h2 := hK₂ hT hsub
  have hc_nn : 0 ≤ C₁ * P.Re_ν * (P.Re_β + P.Re_ν) := by
    have := P.Re_ν_pos; have := P.Re_β_pos; positivity
  have hlog_le : P.Re_ν / T * Real.log ((sobolevH n (u 0) + η) / η) ≤
      Klog * (T ^ (-(1 / 3 : ℝ)) + T ^ (-1 : ℝ)) := by
    have hTinv : P.Re_ν / T * Real.log ((sobolevH n (u 0) + η) / η) =
        P.Re_ν * Real.log ((sobolevH n (u 0) + η) / η) * T ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one]; ring
    have hlog1 := mul_le_mul_of_nonneg_right (le_max_left _ 0 :
      P.Re_ν * Real.log ((sobolevH n (u 0) + η) / η) ≤ Klog) (Real.rpow_nonneg hT.le (-1))
    have hlog2 := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (Real.rpow_nonneg hT.le (-(1 / 3 : ℝ))) : T ^ (-1 : ℝ) ≤ T ^ (-(1 / 3 : ℝ)) + T ^ (-1 : ℝ))
      (le_max_right _ 0 : 0 ≤ Klog)
    linarith
  have hsup := mul_le_mul_of_nonneg_left h2 hc_nn
  dsimp [K] at hlog_le ⊢; linarith

/-- Unconditional asymptotic higher-order ratio bound for all `P` and `\eta > 0`. -/
theorem exists_limsup_timeAvg_sobolevH_succ_div_add_le {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
        IsPeriodicITTSolutionOn 2 P U u p → ∀ {η : ℝ}, 0 < η → Set.Ici (0 : ℝ) ⊆ U →
          Filter.limsup (fun T ↦ timeAvg T (fun t ↦
            sobolevH (n + 1) (u t) / (sobolevH n (u t) + η))) Filter.atTop ≤
            2 * P.α₀ * P.Re_ν +
              C * P.Re_ν * (P.Re_β + P.Re_ν) * max (P.α₀ * P.Re_ν) 1 * P.activityParam := by
  obtain ⟨C, hC_pos, hC⟩ := timeAvg_sobolevH_succ_div_add_finite_le hn
  refine ⟨C, hC_pos, fun {P U} hU {u p} hsol {η} hη hsub ↦ ?_⟩
  obtain ⟨K, _, hK⟩ := hC hU hsol hη
  exact limsup_timeAvg_rpow_transient (fun hT ↦ timeAvg_nonneg hT fun _ _ ↦ div_nonneg
    (sobolevH_nonneg (n + 1) _) (add_pos_of_nonneg_of_pos (sobolevH_nonneg n _) hη).le)
    (by norm_num) zero_lt_one fun hT ↦ hK hT fun _ hτ ↦ hsub hτ.1

private lemma timeAvg_sobolevH_succ_div_add_dominant_finite_le {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      1 ≤ P.α₀ * P.Re_ν → P.Re_β ≤ P.Re_ν →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
        IsPeriodicITTSolutionOn 2 P U u p → ∀ {η : ℝ}, 0 < η →
          ∃ K ≥ 0, ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
            timeAvg T (fun t ↦ sobolevH (n + 1) (u t) / (sobolevH n (u t) + η)) ≤
              C * P.α₀ * P.activityParam * P.Re_ν ^ 3 +
                K * (T ^ (-(1 / 3 : ℝ)) + T ^ (-1 : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := timeAvg_sobolevH_succ_div_add_finite_le hn
  refine ⟨2 + 2 * C, by positivity, fun {P U} hU hRe hβν {u p} hsol {η} hη ↦ ?_⟩
  obtain ⟨K, hK_nn, hK⟩ := hC hU hsol hη
  refine ⟨K, hK_nn, fun {T} hT hsub ↦ ?_⟩
  have h1 := hK hT hsub
  have hα := P.α₀_pos; have hν := P.Re_ν_pos; have hA := P.activityParam_pos; have hβ := P.Re_β_pos
  have hAν2 : 1 ≤ P.activityParam * P.Re_ν ^ 2 := by
    have hdiv : 1 ≤ P.Re_ν / P.Re_β := (one_le_div hβ).mpr hβν
    rw [show P.activityParam * P.Re_ν ^ 2 = (P.α₀ * P.Re_ν) * (P.Re_ν / P.Re_β) by
      rw [DimensionlessITT.activityParam_def]; ring]
    nlinarith
  have ht1 : 2 * P.α₀ * P.Re_ν ≤ 2 * P.α₀ * P.activityParam * P.Re_ν ^ 3 := by
    nlinarith [mul_pos hα hν]
  have ht2 : C * P.Re_ν * (P.Re_β + P.Re_ν) * max (P.α₀ * P.Re_ν) 1 * P.activityParam ≤
      2 * C * P.α₀ * P.activityParam * P.Re_ν ^ 3 := by
    rw [max_eq_left hRe]
    nlinarith [mul_pos hC_pos (mul_pos hν (mul_pos (mul_pos hα hν) hA))]
  linarith

/-- Dominant-parameters asymptotic higher-order ratio bound under
`1 \le \alpha_0 \mathrm{Re}_\nu` and `\mathrm{Re}_\beta \le \mathrm{Re}_\nu`. -/
theorem exists_limsup_timeAvg_sobolevH_succ_div_add_le_of_dominant {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      1 ≤ P.α₀ * P.Re_ν → P.Re_β ≤ P.Re_ν →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
        IsPeriodicITTSolutionOn 2 P U u p → ∀ {η : ℝ}, 0 < η → Set.Ici (0 : ℝ) ⊆ U →
          Filter.limsup (fun T ↦ timeAvg T (fun t ↦
            sobolevH (n + 1) (u t) / (sobolevH n (u t) + η))) Filter.atTop ≤
            C * P.α₀ * P.activityParam * P.Re_ν ^ 3 := by
  obtain ⟨C, hC_pos, hC⟩ := timeAvg_sobolevH_succ_div_add_dominant_finite_le hn
  refine ⟨C, hC_pos, fun {P U} hU hRe hβν {u p} hsol {η} hη hsub ↦ ?_⟩
  obtain ⟨K, _, hK⟩ := hC hU hRe hβν hsol hη
  exact limsup_timeAvg_rpow_transient (fun hT ↦ timeAvg_nonneg hT fun _ _ ↦ div_nonneg
    (sobolevH_nonneg (n + 1) _) (add_pos_of_nonneg_of_pos (sobolevH_nonneg n _) hη).le)
    (by norm_num) zero_lt_one fun hT ↦ hK hT fun _ hτ ↦ hsub hτ.1

/-! ### 4. Inductive `P_{n,1}` Hierarchy (`n \ge 2`, `\label{pn5}`–`\label{Pn6}`) -/

private lemma planarNormP_one_succ_holder {n : ℕ} (hn : 2 ≤ n) {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U) {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hsol : IsPeriodicITTSolutionOn 2 P U u p)
    {T η : ℝ} (hT : 0 < T) (hη : 0 < η) (hsub : Set.Icc 0 T ⊆ U) :
    timeAvg T (fun t ↦ planarNormP (n + 1) 1 (u t)) ≤
      timeAvg T (fun t ↦ sobolevH (n + 1) (u t) / (sobolevH n (u t) + η)) ^
          (1 / ((n : ℝ) + 1)) *
        (timeAvg T (fun t ↦ planarNormP n 1 (u t)) + η ^ (1 / (n : ℝ))) ^
          ((n : ℝ) / ((n : ℝ) + 1)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hp_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := one_div_pos.mpr hn1_pos
  have hq_pos : (0 : ℝ) < (n : ℝ) / ((n : ℝ) + 1) := div_pos hn_pos hn1_pos
  have hpq : 1 / ((n : ℝ) + 1) + (n : ℝ) / ((n : ℝ) + 1) = 1 := by field_simp; ring
  have hHn_c := (continuousOn_sobolevH hU hsol n).mono hsub
  have hHn1_c := (continuousOn_sobolevH hU hsol (n + 1)).mono hsub
  have hden_pos : ∀ t, 0 < sobolevH n (u t) + η :=
    fun t ↦ add_pos_of_nonneg_of_pos (sobolevH_nonneg n (u t)) hη
  let f : ℝ → ℝ := fun t ↦ sobolevH (n + 1) (u t) / (sobolevH n (u t) + η)
  let g : ℝ → ℝ := fun t ↦ (sobolevH n (u t) + η) ^ (1 / (n : ℝ))
  have hf_c : ContinuousOn f (Icc 0 T) :=
    hHn1_c.div (hHn_c.fun_add (continuousOn_const (c := η))) fun t _ ↦ (hden_pos t).ne'
  have hg_c : ContinuousOn g (Icc 0 T) :=
    (hHn_c.fun_add (continuousOn_const (c := η))).rpow_const fun t _ ↦ Or.inl (hden_pos t).ne'
  have heq : (fun t ↦ planarNormP (n + 1) 1 (u t)) =
      fun t ↦ f t ^ (1 / ((n : ℝ) + 1)) * g t ^ ((n : ℝ) / ((n : ℝ) + 1)) := funext fun t ↦ by
    dsimp only [f, g]
    rw [planarNormP_one_eq_sobolevH_rpow (by omega : 1 ≤ n + 1), Nat.cast_add, Nat.cast_one,
      Real.div_rpow (sobolevH_nonneg (n + 1) (u t)) (hden_pos t).le,
      ← Real.rpow_mul (hden_pos t).le,
      show (1 / (n : ℝ)) * ((n : ℝ) / ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) by field_simp,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hden_pos t) _).ne']
  have hholder := heq ▸ timeAvg_mul_rpow_le hT hp_pos hq_pos hpq hf_c hg_c
    (fun t _ ↦ div_nonneg (sobolevH_nonneg (n + 1) (u t)) (hden_pos t).le)
    fun t _ ↦ Real.rpow_nonneg (hden_pos t).le _
  have hg_pt : ∀ t ∈ Icc 0 T, g t ≤ planarNormP n 1 (u t) + η ^ (1 / (n : ℝ)) := fun t _ ↦ by
    dsimp only [g]
    rw [planarNormP_one_eq_sobolevH_rpow (by omega : 1 ≤ n)]
    exact Real.rpow_add_le_add_rpow (sobolevH_nonneg n (u t)) hη.le (one_div_nonneg.mpr hn_pos.le)
      ((one_div_le hn_pos zero_lt_one).mpr
        (by simpa using (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n)))
  have hg_avg : timeAvg T g ≤ timeAvg T (fun t ↦ planarNormP n 1 (u t)) + η ^ (1 / (n : ℝ)) := by
    have hP_c : ContinuousOn (fun t ↦ planarNormP n 1 (u t)) (Icc 0 T) := by
      simp_rw [funext fun t ↦ planarNormP_one_eq_sobolevH_rpow (by omega : 1 ≤ n) (u t)]
      exact hHn_c.rpow_const fun _ _ ↦ Or.inr (one_div_nonneg.mpr hn_pos.le)
    have hmono := timeAvg_mono hT (hg_c.intervalIntegrable_of_Icc (μ := volume) hT.le)
      ((hP_c.intervalIntegrable_of_Icc (μ := volume) hT.le).add intervalIntegrable_const) hg_pt
    rwa [timeAvg_add (hP_c.intervalIntegrable_of_Icc (μ := volume) hT.le) intervalIntegrable_const,
      timeAvg_const hT.ne'] at hmono
  exact hholder.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (timeAvg_nonneg hT fun t _ ↦ Real.rpow_nonneg (hden_pos t).le _) hg_avg hq_pos.le)
    (Real.rpow_nonneg (timeAvg_nonneg hT fun t _ ↦
      div_nonneg (sobolevH_nonneg (n + 1) (u t)) (hden_pos t).le) _))

private lemma p_one_succ_step {n : ℕ} (hn : 2 ≤ n) (Q : DimensionlessITT → Prop)
    {M_n B_rat : DimensionlessITT → ℝ} (hM_pos : ∀ P, 0 < M_n P) (hB_pos : ∀ P, 0 < B_rat P)
    {e_n S_n : ℝ} (he_n : 0 < e_n) (hS_n : 1 ≤ S_n) (heS : e_n ≤ S_n)
    (hIH : ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U → Q P →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
        IsPeriodicITTSolutionOn 2 P U u p → ∃ K ≥ 0, ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
          timeAvg T (fun t ↦ planarNormP n 1 (u t)) ≤ M_n P + K * (T ^ (-e_n) + T ^ (-S_n)))
    (hRat : ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U → Q P →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
        IsPeriodicITTSolutionOn 2 P U u p → ∀ {η : ℝ}, 0 < η →
          ∃ K ≥ 0, ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
            timeAvg T (fun t ↦ sobolevH (n + 1) (u t) / (sobolevH n (u t) + η)) ≤
              B_rat P + K * (T ^ (-(1 / 3 : ℝ)) + T ^ (-1 : ℝ))) :
    let p : ℝ := 1 / ((n : ℝ) + 1); let q : ℝ := (n : ℝ) / ((n : ℝ) + 1)
    let e' := min (p / 3) (q * e_n); let S' := max 1 (p + q * S_n)
    0 < e' ∧ 1 ≤ S' ∧ e' ≤ S' ∧ ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U → Q P →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {p' : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
        IsPeriodicITTSolutionOn 2 P U u p' → ∃ K ≥ 0, ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
          timeAvg T (fun t ↦ planarNormP (n + 1) 1 (u t)) ≤
            B_rat P ^ p * (2 * M_n P) ^ q + K * (T ^ (-e') + T ^ (-S')) := by
  intro p q e' S'
  have hn_pos : (0 : ℝ) < n := by positivity
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hp1 : p ≤ 1 := (one_div_le (by positivity) zero_lt_one).mpr (by linarith)
  have hq1 : q ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have he' : 0 < e' := lt_min (by positivity) (mul_pos hq_pos he_n)
  have hS' : 1 ≤ S' := le_max_left _ _
  have heS' : e' ≤ S' := le_trans (min_le_left _ _) (le_trans (by linarith) hS')
  refine ⟨he', hS', heS', fun {P U} hU hQ {u p'} hsol ↦ ?_⟩
  let η : ℝ := (M_n P) ^ n
  have hη : 0 < η := pow_pos (hM_pos P) n
  have hη_pow : η ^ (1 / (n : ℝ)) = M_n P := by
    dsimp [η]; rw [← Real.rpow_natCast (M_n P) n, ← Real.rpow_mul (hM_pos P).le,
      mul_one_div_cancel hn_pos.ne', Real.rpow_one]
  obtain ⟨K₁, hK₁_nn, hK₁⟩ := hRat hU hQ hsol hη
  obtain ⟨K₂, hK₂_nn, hK₂⟩ := hIH hU hQ hsol
  let B := B_rat P; let G := 2 * M_n P
  have hB : 0 ≤ B := (hB_pos P).le; have hG : 0 ≤ G := by dsimp [G]; linarith [hM_pos P]
  let K := 4 * (B ^ p * K₂ ^ q + K₁ ^ p * G ^ q + K₁ ^ p * K₂ ^ q)
  refine ⟨K, by dsimp [K]; positivity, fun {T} hT hsub ↦ ?_⟩
  have hhol := planarNormP_one_succ_holder hn hU hsol hT hη hsub
  have hA_pow := rpow_two_transient_le (timeAvg_nonneg hT fun t _ ↦ div_nonneg
    (sobolevH_nonneg (n + 1) (u t)) (add_pos_of_nonneg_of_pos (sobolevH_nonneg n (u t)) hη).le)
    hB hK₁_nn hT hp_pos.le hp1 (hK₁ hT hsub)
  rw [show p * (1 / 3 : ℝ) = p / 3 by ring, mul_one] at hA_pow
  have hG_bd : timeAvg T (fun t ↦ planarNormP n 1 (u t)) + η ^ (1 / (n : ℝ)) ≤
      G + K₂ * (T ^ (-e_n) + T ^ (-S_n)) := by
    dsimp [G]; rw [hη_pow]; linarith [hK₂ hT hsub]
  have hG_pow := rpow_two_transient_le (add_nonneg (timeAvg_nonneg hT fun _ _ ↦
    planarNormP_nonneg n 1 (u _)) (Real.rpow_nonneg hη.le _)) hG hK₂_nn hT hq_pos.le hq1 hG_bd
  have hmul := hhol.trans (mul_le_mul hA_pow hG_pow
    (Real.rpow_nonneg (add_nonneg (timeAvg_nonneg hT fun _ _ ↦ planarNormP_nonneg n 1 _)
      (Real.rpow_nonneg hη.le _)) _)
    (add_nonneg (Real.rpow_nonneg hB _) (mul_nonneg (Real.rpow_nonneg hK₁_nn _) (by positivity))))
  have hpe : e' ≤ p / 3 := min_le_left _ _
  have hpS : p ≤ S' := le_trans (le_add_of_nonneg_right (mul_nonneg hq_pos.le
    (zero_le_one.trans hS_n))) (le_max_right 1 _)
  have hqe : e' ≤ q * e_n := min_le_right _ _
  have hqS : q * S_n ≤ S' := le_trans (le_add_of_nonneg_left hp_pos.le) (le_max_right 1 _)
  have hqe_S : q * e_n ≤ S' := (mul_le_mul_of_nonneg_left heS hq_pos.le).trans hqS
  have h_pe_S : p / 3 ≤ S' := le_trans (by linarith [hp_pos]) hpS
  have h_p_e : e' ≤ p := le_trans hpe (by linarith [hp_pos])
  have h_qS_e : e' ≤ q * S_n := le_trans hqe (mul_le_mul_of_nonneg_left heS hq_pos.le)
  have h1 : B ^ p * (K₂ ^ q * (T ^ (-(q * e_n)) + T ^ (-(q * S_n)))) ≤
      B ^ p * K₂ ^ q * (2 * (T ^ (-e') + T ^ (-S'))) := by
    rw [← mul_assoc (B ^ p)]
    exact mul_le_mul_of_nonneg_left (rpow_neg_pair_le hT hqe hqe_S h_qS_e hqS) (by positivity)
  have h2 : K₁ ^ p * (T ^ (-(p / 3)) + T ^ (-p)) * G ^ q ≤
      K₁ ^ p * G ^ q * (2 * (T ^ (-e') + T ^ (-S'))) := by
    rw [mul_right_comm (K₁ ^ p)]
    exact mul_le_mul_of_nonneg_left (rpow_neg_pair_le hT hpe h_pe_S h_p_e hpS) (by positivity)
  have h3 : K₁ ^ p * (T ^ (-(p / 3)) + T ^ (-p)) *
      (K₂ ^ q * (T ^ (-(q * e_n)) + T ^ (-(q * S_n)))) ≤
      K₁ ^ p * K₂ ^ q * (4 * (T ^ (-e') + T ^ (-S'))) := by
    have hpeS : p / 3 + q * e_n ≤ S' :=
      (add_le_add (by linarith [hp_pos]) (mul_le_mul_of_nonneg_left heS hq_pos.le)).trans
        (le_max_right 1 _)
    have hpeS2 : p / 3 + q * S_n ≤ S' := (add_le_add (by linarith [hp_pos]) le_rfl).trans
      (le_max_right 1 _)
    have hpS1 : p + q * e_n ≤ S' :=
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left heS hq_pos.le)).trans (le_max_right 1 _)
    have hpS2 : p + q * S_n ≤ S' := le_max_right 1 _
    have ha1 := rpow_neg_le_two_rpow hT
      (hpe.trans (le_add_of_nonneg_right (mul_pos hq_pos he_n).le)) hpeS
    have ha2 := rpow_neg_le_two_rpow hT (hpe.trans (le_add_of_nonneg_right
      (mul_pos hq_pos (zero_lt_one.trans_le hS_n)).le)) hpeS2
    have ha3 := rpow_neg_le_two_rpow hT
      (h_p_e.trans (le_add_of_nonneg_right (mul_pos hq_pos he_n).le)) hpS1
    have ha4 := rpow_neg_le_two_rpow hT (h_p_e.trans (le_add_of_nonneg_right
      (mul_pos hq_pos (zero_lt_one.trans_le hS_n)).le)) hpS2
    have hmul_eq : (T ^ (-(p / 3)) + T ^ (-p)) * (T ^ (-(q * e_n)) + T ^ (-(q * S_n))) =
        T ^ (-(p / 3 + q * e_n)) + T ^ (-(p / 3 + q * S_n)) +
        T ^ (-(p + q * e_n)) + T ^ (-(p + q * S_n)) := by
      rw [add_mul, mul_add, mul_add, ← add_assoc]; simp_rw [← Real.rpow_add hT]
      rw [show -(p / 3) + -(q * e_n) = -(p / 3 + q * e_n) by ring,
        show -(p / 3) + -(q * S_n) = -(p / 3 + q * S_n) by ring,
        show -p + -(q * e_n) = -(p + q * e_n) by ring,
        show -p + -(q * S_n) = -(p + q * S_n) by ring]
    calc _ = (K₁ ^ p * K₂ ^ q) * ((T ^ (-(p / 3)) + T ^ (-p)) *
          (T ^ (-(q * e_n)) + T ^ (-(q * S_n)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [hmul_eq]; linarith) (by positivity)
  have hpow_nn : 0 ≤ T ^ (-e') + T ^ (-S') := by positivity
  have hK1 : B ^ p * K₂ ^ q * (2 * (T ^ (-e') + T ^ (-S'))) +
      K₁ ^ p * G ^ q * (2 * (T ^ (-e') + T ^ (-S'))) +
      K₁ ^ p * K₂ ^ q * (4 * (T ^ (-e') + T ^ (-S'))) ≤ K * (T ^ (-e') + T ^ (-S')) := by
    dsimp [K]
    have : 0 ≤ B ^ p * K₂ ^ q * (T ^ (-e') + T ^ (-S')) := by positivity
    have : 0 ≤ K₁ ^ p * G ^ q * (T ^ (-e') + T ^ (-S')) := by positivity
    linarith
  rw [show (B ^ p + K₁ ^ p * (T ^ (-(p / 3)) + T ^ (-p))) *
      (G ^ q + K₂ ^ q * (T ^ (-(q * e_n)) + T ^ (-(q * S_n)))) =
      B ^ p * G ^ q + B ^ p * (K₂ ^ q * (T ^ (-(q * e_n)) + T ^ (-(q * S_n)))) +
      K₁ ^ p * (T ^ (-(p / 3)) + T ^ (-p)) * G ^ q +
      K₁ ^ p * (T ^ (-(p / 3)) + T ^ (-p)) * (K₂ ^ q * (T ^ (-(q * e_n)) + T ^ (-(q * S_n)))) by
    ring] at hmul
  linarith

/-- Finite-horizon dominant-parameters `P_{n,1}` bound (`n \ge 2`). -/
theorem exists_timeAvg_planarNormP_one_succ_le_of_dominant {n : ℕ} (hn : 2 ≤ n) :
    ∃ C > 0, ∃ e > (0 : ℝ), ∃ S : ℝ, 1 ≤ S ∧ ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      1 ≤ P.α₀ * P.Re_ν → P.Re_β ≤ P.Re_ν →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
        IsPeriodicITTSolutionOn 2 P U u p → ∃ K ≥ 0, ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
          timeAvg T (fun t ↦ planarNormP n 1 (u t)) ≤
            C * P.α₀ ^ (((n : ℝ) + 1) / n) * P.activityParam ^ (((n : ℝ) - 1) / n) *
              P.Re_ν ^ (3 * ((n : ℝ) - 1) / n) + K * (T ^ (-e) + T ^ (-S)) := by
  suffices h : ∃ C > 0, ∃ e > (0 : ℝ), ∃ S : ℝ, 1 ≤ S ∧ e ≤ S ∧
      ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U → 1 ≤ P.α₀ * P.Re_ν → P.Re_β ≤ P.Re_ν →
        ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
          {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
          IsPeriodicITTSolutionOn 2 P U u p → ∃ K ≥ 0, ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
            timeAvg T (fun t ↦ planarNormP n 1 (u t)) ≤
              C * P.α₀ ^ (((n : ℝ) + 1) / n) * P.activityParam ^ (((n : ℝ) - 1) / n) *
                P.Re_ν ^ (3 * ((n : ℝ) - 1) / n) + K * (T ^ (-e) + T ^ (-S)) by
    rcases h with ⟨C, hC, e, he, S, hS, _, hbd⟩; exact ⟨C, hC, e, he, S, hS, hbd⟩
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨1, zero_lt_one, 1 / 2, by norm_num, 1, le_rfl, by norm_num,
      fun {P U} hU hRe _ {u p} hsol ↦ ?_⟩
    let K₀ := P.α₀ * P.Re_ν ^ 2 * sobolevH 0 (u 0) + P.Re_ν * sobolevH 1 (u 0) / 2
    have hK₀ : 0 ≤ K₀ := by
      have := P.α₀_pos; have := P.Re_ν_pos; have := sobolevH_nonneg 0 (u 0)
      have := sobolevH_nonneg 1 (u 0); positivity
    refine ⟨Real.sqrt K₀, Real.sqrt_nonneg _, fun {T} hT hsub ↦ ?_⟩
    have h2 := hsol.timeAvg_planarNormP_two_one_le_of_one_le hU hT hsub hRe
    have hmain : Real.sqrt P.activityParam * (P.α₀ * P.Re_ν) ^ (3 / 2 : ℝ) =
        1 * P.α₀ ^ (((2 : ℕ) + 1 : ℝ) / (2 : ℕ)) * P.activityParam ^ (((2 : ℕ) - 1 : ℝ) / (2 : ℕ)) *
          P.Re_ν ^ (3 * ((2 : ℕ) - 1 : ℝ) / (2 : ℕ)) := by
      rw [Real.sqrt_eq_rpow, Real.mul_rpow P.α₀_pos.le P.Re_ν_pos.le]; norm_num; ring
    have htr : Real.sqrt (K₀ / T) ≤ Real.sqrt K₀ * (T ^ (-(1 / 2 : ℝ)) + T ^ (-1 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.div_rpow hK₀ hT.le, div_eq_mul_inv, ← Real.rpow_neg hT.le,
        ← Real.sqrt_eq_rpow]
      linarith [mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hT.le (-1)) :
        T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) + T ^ (-1 : ℝ)) (Real.sqrt_nonneg K₀)]
    rw [hmain] at h2; linarith
  | @succ k hk ih =>
    rcases ih with ⟨C_k, hCk_pos, e_k, hek, S_k, hSk, heSk, hIH⟩
    obtain ⟨C_r, hCr_pos, hRat⟩ :=
      timeAvg_sobolevH_succ_div_add_dominant_finite_le (by omega : 1 ≤ k)
    let Q := fun P : DimensionlessITT ↦ 1 ≤ P.α₀ * P.Re_ν ∧ P.Re_β ≤ P.Re_ν
    let M_k : DimensionlessITT → ℝ := fun P ↦ C_k * P.α₀ ^ (((k : ℝ) + 1) / k) *
      P.activityParam ^ (((k : ℝ) - 1) / k) * P.Re_ν ^ (3 * ((k : ℝ) - 1) / k)
    let B_r : DimensionlessITT → ℝ := fun P ↦ C_r * P.α₀ * P.activityParam * P.Re_ν ^ 3
    have hM_pos : ∀ P : DimensionlessITT, 0 < M_k P := fun P ↦ by
      have := P.α₀_pos; have := P.activityParam_pos; have := P.Re_ν_pos; dsimp [M_k]; positivity
    have hB_pos : ∀ P : DimensionlessITT, 0 < B_r P := fun P ↦ by
      have := P.α₀_pos; have := P.activityParam_pos; have := P.Re_ν_pos; dsimp [B_r]; positivity
    obtain ⟨he', hS', heS', hstep⟩ := p_one_succ_step hk Q hM_pos hB_pos hek hSk heSk
      (fun {P U} hU hQ {u p} hsol ↦ hIH hU hQ.1 hQ.2 hsol)
      (fun {P U} hU hQ {u p} hsol {η} hη ↦ hRat hU hQ.1 hQ.2 hsol hη)
    let p : ℝ := 1 / ((k : ℝ) + 1); let q : ℝ := (k : ℝ) / ((k : ℝ) + 1)
    refine ⟨C_r ^ p * (2 * C_k) ^ q, by positivity, _, he', _, hS', heS',
      fun {P U} hU hRe hβν {u p'} hsol ↦ ?_⟩
    obtain ⟨K, hK_nn, hK⟩ := hstep hU ⟨hRe, hβν⟩ hsol
    refine ⟨K, hK_nn, fun {T} hT hsub ↦ (hK hT hsub).trans_eq ?_⟩
    have hα := P.α₀_pos; have hA := P.activityParam_pos; have hν := P.Re_ν_pos
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    dsimp [B_r, M_k]
    rw [Real.mul_rpow (by positivity) (pow_nonneg hν.le 3),
      Real.mul_rpow (by positivity) hA.le, Real.mul_rpow hCr_pos.le hα.le,
      Real.mul_rpow zero_le_two (by positivity),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hν.le _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hA.le _),
      Real.mul_rpow hCk_pos.le (Real.rpow_nonneg hα.le _),
      ← Real.rpow_natCast P.Re_ν 3, ← Real.rpow_mul hν.le, ← Real.rpow_mul hα.le,
      ← Real.rpow_mul hA.le, ← Real.rpow_mul hν.le]
    have eα : P.α₀ ^ p * P.α₀ ^ (((k : ℝ) + 1) / k * q) =
        P.α₀ ^ ((((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_add hα]; congr 1; dsimp [p, q]; push_cast; field_simp; ring
    have eA : P.activityParam ^ p * P.activityParam ^ (((k : ℝ) - 1) / k * q) =
        P.activityParam ^ ((((k + 1 : ℕ) : ℝ) - 1) / ((k + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_add hA]; congr 1; dsimp [p, q]; push_cast; field_simp; ring
    have eν : P.Re_ν ^ (((3 : ℕ) : ℝ) * p) * P.Re_ν ^ (3 * ((k : ℝ) - 1) / k * q) =
        P.Re_ν ^ (3 * (((k + 1 : ℕ) : ℝ) - 1) / ((k + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_add hν]; congr 1; dsimp [p, q]; push_cast; field_simp; ring
    calc _ = C_r ^ p * (2 ^ q * C_k ^ q) * (P.α₀ ^ p * P.α₀ ^ (((k : ℝ) + 1) / k * q)) *
          (P.activityParam ^ p * P.activityParam ^ (((k : ℝ) - 1) / k * q)) *
          (P.Re_ν ^ (((3 : ℕ) : ℝ) * p) * P.Re_ν ^ (3 * ((k : ℝ) - 1) / k * q)) +
          K * (T ^ (-min (p / 3) (q * e_k)) + T ^ (-max 1 (p + q * S_k))) := by ring
      _ = _ := by rw [← Real.mul_rpow zero_le_two hCk_pos.le, eα, eA, eν]

/-- Asymptotic dominant-parameters `P_{n,1}` bound (`n \ge 2`). -/
theorem exists_limsup_timeAvg_planarNormP_one_succ_le_of_dominant {n : ℕ} (hn : 2 ≤ n) :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      1 ≤ P.α₀ * P.Re_ν → P.Re_β ≤ P.Re_ν →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
        IsPeriodicITTSolutionOn 2 P U u p → Set.Ici (0 : ℝ) ⊆ U →
          Filter.limsup (fun T ↦ timeAvg T (fun t ↦ planarNormP n 1 (u t))) Filter.atTop ≤
            C * P.α₀ ^ (((n : ℝ) + 1) / n) * P.activityParam ^ (((n : ℝ) - 1) / n) *
              P.Re_ν ^ (3 * ((n : ℝ) - 1) / n) := by
  obtain ⟨C, hC, e, he, S, hS, hbd⟩ := exists_timeAvg_planarNormP_one_succ_le_of_dominant hn
  refine ⟨C, hC, fun {P U} hU hRe hβν {u p} hsol hsub ↦ ?_⟩
  obtain ⟨K, _, hK⟩ := hbd hU hRe hβν hsol
  exact limsup_timeAvg_rpow_transient
    (fun hT ↦ timeAvg_nonneg hT fun _ _ ↦ planarNormP_nonneg n 1 _)
    he (zero_lt_one.trans_le hS) fun hT ↦ hK hT fun _ hτ ↦ hsub hτ.1

/-- Alternative grouped dominant-parameters `P_{n,1}` bound (`n \ge 2`). -/
theorem exists_limsup_timeAvg_planarNormP_one_succ_le_of_dominant_alt {n : ℕ} (hn : 2 ≤ n) :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      1 ≤ P.α₀ * P.Re_ν → P.Re_β ≤ P.Re_ν →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
        IsPeriodicITTSolutionOn 2 P U u p → Set.Ici (0 : ℝ) ⊆ U →
          Filter.limsup (fun T ↦ timeAvg T (fun t ↦ planarNormP n 1 (u t))) Filter.atTop ≤
            C * P.α₀ ^ (2 / (n : ℝ)) *
              (P.α₀ * P.activityParam * P.Re_ν ^ 3) ^ (((n : ℝ) - 1) / n) := by
  obtain ⟨C, hC, hbd⟩ := exists_limsup_timeAvg_planarNormP_one_succ_le_of_dominant hn
  refine ⟨C, hC, fun {P U} hU hRe hβν {u p} hsol hsub ↦ (hbd hU hRe hβν hsol hsub).trans_eq ?_⟩
  have hα := P.α₀_pos; have hA := P.activityParam_pos; have hν := P.Re_ν_pos
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hα_split : P.α₀ ^ (((n : ℝ) + 1) / n) =
      P.α₀ ^ (2 / (n : ℝ)) * P.α₀ ^ (((n : ℝ) - 1) / n) := by
    rw [← Real.rpow_add hα]; congr 1; field_simp; ring
  rw [hα_split, Real.mul_rpow (mul_pos hα hA).le (pow_nonneg hν.le 3),
    Real.mul_rpow hα.le hA.le, ← Real.rpow_natCast P.Re_ν 3, ← Real.rpow_mul hν.le]
  have hν_exp : ((3 : ℕ) : ℝ) * (((n : ℝ) - 1) / n) = 3 * ((n : ℝ) - 1) / n := by push_cast; ring
  rw [hν_exp]; ring

/-- Subcritical zero asymptotic limit for `\langle P_{n,1} \rangle_T` (`n \ge 2`) when
`\alpha_0 \mathrm{Re}_\nu < (2\pi)^2`. -/
theorem exists_limsup_timeAvg_planarNormP_one_succ_eq_zero_of_lt {n : ℕ} (hn : 2 ≤ n)
    {P : DimensionlessITT} {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hsol : IsPeriodicITTSolutionOn 2 P U u p)
    (hsub : Set.Ici (0 : ℝ) ⊆ U) (hlt : P.α₀ * P.Re_ν < (2 * Real.pi) ^ 2) :
    Filter.limsup (fun T ↦ timeAvg T (fun t ↦ planarNormP n 1 (u t))) Filter.atTop = 0 := by
  suffices hlim : Tendsto (fun T ↦ timeAvg T (fun t ↦ planarNormP n 1 (u t))) atTop (𝓝 0) from
    hlim.limsup_eq
  induction n, hn using Nat.le_induction with
  | base =>
    let Ksub := P.Re_ν * sobolevH 1 (u 0) / (2 * (1 - P.α₀ * P.Re_ν / (2 * Real.pi) ^ 2))
    have hK_lim : Tendsto (fun T : ℝ ↦ Real.sqrt (Ksub / T)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero, Function.comp_def, id_eq] using
        (tendsto_const_nhds.div_atTop tendsto_id).sqrt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hK_lim
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦
        timeAvg_nonneg hT fun _ _ ↦ planarNormP_nonneg 2 1 _)
      ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
    exact (hsol.timeAvg_planarNormP_two_one_le_subcrit hU hT (fun _ hτ ↦ hsub hτ.1) hlt).trans_eq
      (by dsimp [Ksub]; rw [div_div])
  | @succ k hk ih =>
    obtain ⟨C, hC_pos, hRat⟩ := timeAvg_sobolevH_succ_div_add_finite_le (by omega : 1 ≤ k)
    let M := 2 * P.α₀ * P.Re_ν +
      C * P.Re_ν * (P.Re_β + P.Re_ν) * max (P.α₀ * P.Re_ν) 1 * P.activityParam + 1
    have hM_pos : 0 < M := by
      have := P.α₀_pos; have := P.Re_ν_pos; have := P.Re_β_pos; have := P.activityParam_pos
      dsimp [M]; positivity
    have hk_pos : (0 : ℝ) < k := by positivity
    let p_e : ℝ := 1 / ((k : ℝ) + 1); let q_e : ℝ := (k : ℝ) / ((k : ℝ) + 1)
    have hpe : 0 < p_e := by dsimp [p_e]; positivity
    have hqe : 0 < q_e := by dsimp [q_e]; positivity
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    let δ : ℝ := min 1 ((ε / (2 * M ^ p_e)) ^ (1 / q_e)) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    let η : ℝ := δ ^ k
    have hη_pos : 0 < η := pow_pos hδ_pos k
    have hη_pow : η ^ (1 / (k : ℝ)) = δ := by
      dsimp [η]; rw [← Real.rpow_natCast δ k, ← Real.rpow_mul hδ_pos.le,
        mul_one_div_cancel hk_pos.ne', Real.rpow_one]
    obtain ⟨K_η, _, hK⟩ := hRat hU hsol hη_pos
    have hK_ev : ∀ᶠ T in atTop, K_η * (T ^ (-(1 / 3 : ℝ)) + T ^ (-1 : ℝ)) ≤ 1 := by
      have hlim : Tendsto (fun T : ℝ ↦ K_η * (T ^ (-(1 / 3 : ℝ)) + T ^ (-1 : ℝ)))
          atTop (𝓝 0) := by
        simpa only [add_zero, mul_zero] using
          ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).add
            (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1))).const_mul K_η
      exact hlim.eventually (Iic_mem_nhds zero_lt_one)
    have hIH_ev : ∀ᶠ T in atTop, timeAvg T (fun t ↦ planarNormP k 1 (u t)) ≤ δ := by
      filter_upwards [Metric.tendsto_nhds.mp ih δ hδ_pos] with T hT
      rw [Real.dist_eq, sub_zero, abs_lt] at hT; exact hT.2.le
    filter_upwards [eventually_gt_atTop (0 : ℝ), hK_ev, hIH_ev] with T hT hK_T hIH_T
    have h1 := planarNormP_one_succ_holder hk hU hsol hT hη_pos (fun _ hτ ↦ hsub hτ.1)
    have hr1 : timeAvg T (fun t ↦ sobolevH (k + 1) (u t) / (sobolevH k (u t) + η)) ≤ M :=
      (hK hT (fun _ hτ ↦ hsub hτ.1)).trans (by dsimp [M]; linarith)
    have hr2 : timeAvg T (fun t ↦ planarNormP k 1 (u t)) + η ^ (1 / (k : ℝ)) ≤ 2 * δ := by
      rw [hη_pow]; linarith
    have hbd : timeAvg T (fun t ↦ planarNormP (k + 1) 1 (u t)) ≤ M ^ p_e * (2 * δ) ^ q_e :=
      h1.trans (mul_le_mul (Real.rpow_le_rpow (timeAvg_nonneg hT fun t _ ↦ div_nonneg
        (sobolevH_nonneg (k + 1) (u t)) (add_pos_of_nonneg_of_pos (sobolevH_nonneg k (u t))
          hη_pos).le) hr1 hpe.le) (Real.rpow_le_rpow (add_nonneg (timeAvg_nonneg hT fun _ _ ↦
        planarNormP_nonneg k 1 _) (Real.rpow_nonneg hη_pos.le _)) hr2 hqe.le)
        (Real.rpow_nonneg (add_nonneg (timeAvg_nonneg hT fun _ _ ↦ planarNormP_nonneg k 1 _)
          (Real.rpow_nonneg hη_pos.le _)) _) (Real.rpow_nonneg hM_pos.le _))
    have h2δ : (2 * δ) ^ q_e ≤ ε / (2 * M ^ p_e) := by
      have hle : 2 * δ ≤ (ε / (2 * M ^ p_e)) ^ (1 / q_e) := by
        dsimp [δ]; linarith [min_le_right (1 : ℝ) ((ε / (2 * M ^ p_e)) ^ (1 / q_e))]
      refine (Real.rpow_le_rpow (by positivity) hle hqe.le).trans_eq ?_
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hqe.ne', Real.rpow_one]
    have hMp : M ^ p_e * (ε / (2 * M ^ p_e)) = ε / 2 := by
      have : M ^ p_e ≠ 0 := (Real.rpow_pos_of_pos hM_pos p_e).ne'; field_simp
    have hpos_avg := timeAvg_nonneg hT fun t _ ↦ planarNormP_nonneg (k + 1) 1 (u t)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos_avg]
    exact (hbd.trans (mul_le_mul_of_nonneg_left h2δ (Real.rpow_nonneg hM_pos.le _))).trans_lt
      (by rw [hMp]; linarith)

/-- Asymptotic `P_{n,1}` bound (`n \ge 2`) assuming only `\mathrm{Re}_\beta \le \mathrm{Re}_\nu`. -/
theorem exists_limsup_timeAvg_planarNormP_one_succ_le_of_reBeta_le {n : ℕ} (hn : 2 ≤ n) :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U → P.Re_β ≤ P.Re_ν →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
        IsPeriodicITTSolutionOn 2 P U u p → Set.Ici (0 : ℝ) ⊆ U →
          Filter.limsup (fun T ↦ timeAvg T (fun t ↦ planarNormP n 1 (u t))) Filter.atTop ≤
            C * P.α₀ ^ (((n : ℝ) + 1) / n) * P.activityParam ^ (((n : ℝ) - 1) / n) *
              P.Re_ν ^ (3 * ((n : ℝ) - 1) / n) := by
  obtain ⟨C, hC, hbd⟩ := exists_limsup_timeAvg_planarNormP_one_succ_le_of_dominant hn
  refine ⟨C, hC, fun {P U} hU hβν {u p} hsol hsub ↦ ?_⟩
  rcases lt_or_ge (P.α₀ * P.Re_ν) ((2 * Real.pi) ^ 2) with hlt | hge
  · rw [exists_limsup_timeAvg_planarNormP_one_succ_eq_zero_of_lt hn hU hsol hsub hlt]
    have := P.α₀_pos; have := P.activityParam_pos; have := P.Re_ν_pos; positivity
  · exact hbd hU (by nlinarith [Real.two_le_pi]) hβν hsol hsub

/-- Unconditional finite-horizon `P_{n,1}` bound (`n \ge 2`) valid for all `P`. -/
theorem exists_timeAvg_planarNormP_one_succ_le {n : ℕ} (hn : 2 ≤ n) :
    ∃ M : DimensionlessITT → ℝ, (∀ P, 0 < M P) ∧ ∃ e > (0 : ℝ), ∃ S : ℝ, 1 ≤ S ∧
      ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
        ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
          {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
          IsPeriodicITTSolutionOn 2 P U u p → ∃ K ≥ 0, ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
            timeAvg T (fun t ↦ planarNormP n 1 (u t)) ≤ M P + K * (T ^ (-e) + T ^ (-S)) := by
  suffices h : ∃ M : DimensionlessITT → ℝ, (∀ P, 0 < M P) ∧ ∃ e > (0 : ℝ), ∃ S : ℝ, 1 ≤ S ∧ e ≤ S ∧
      ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
        ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
          {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
          IsPeriodicITTSolutionOn 2 P U u p → ∃ K ≥ 0, ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
            timeAvg T (fun t ↦ planarNormP n 1 (u t)) ≤ M P + K * (T ^ (-e) + T ^ (-S)) by
    rcases h with ⟨M, hM, e, he, S, hS, _, hbd⟩; exact ⟨M, hM, e, he, S, hS, hbd⟩
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨fun P ↦ P.α₀ * P.Re_ν * Real.sqrt P.activityParam,
      fun P ↦ mul_pos (mul_pos P.α₀_pos P.Re_ν_pos) (Real.sqrt_pos.mpr P.activityParam_pos),
      1 / 2, by norm_num, 1, le_rfl, by norm_num, fun {P U} hU {u p} hsol ↦ ?_⟩
    let K₀ := P.α₀ * P.Re_ν ^ 2 * sobolevH 0 (u 0) + P.Re_ν * sobolevH 1 (u 0) / 2
    have hK₀ : 0 ≤ K₀ := by
      have := P.α₀_pos; have := P.Re_ν_pos; have := sobolevH_nonneg 0 (u 0)
      have := sobolevH_nonneg 1 (u 0); positivity
    refine ⟨Real.sqrt K₀, Real.sqrt_nonneg _, fun {T} hT hsub ↦ ?_⟩
    have h2 := hsol.timeAvg_planarNormP_two_one_le_sharp hU hT hsub
    have htr : Real.sqrt (K₀ / T) ≤ Real.sqrt K₀ * (T ^ (-(1 / 2 : ℝ)) + T ^ (-1 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.div_rpow hK₀ hT.le, div_eq_mul_inv, ← Real.rpow_neg hT.le,
        ← Real.sqrt_eq_rpow]
      linarith [mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hT.le (-1)) :
        T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) + T ^ (-1 : ℝ)) (Real.sqrt_nonneg K₀)]
    linarith
  | @succ k hk ih =>
    rcases ih with ⟨M_k, hMk_pos, e_k, hek, S_k, hSk, heSk, hIH⟩
    obtain ⟨C_r, hCr_pos, hRat⟩ := timeAvg_sobolevH_succ_div_add_finite_le (by omega : 1 ≤ k)
    let B_r : DimensionlessITT → ℝ := fun P ↦ 2 * P.α₀ * P.Re_ν +
      C_r * P.Re_ν * (P.Re_β + P.Re_ν) * max (P.α₀ * P.Re_ν) 1 * P.activityParam
    have hB_pos : ∀ P : DimensionlessITT, 0 < B_r P := fun P ↦ by
      have := P.α₀_pos; have := P.Re_ν_pos; have := P.Re_β_pos; have := P.activityParam_pos
      dsimp [B_r]; positivity
    obtain ⟨he', hS', heS', hstep⟩ := p_one_succ_step hk (fun _ ↦ True) hMk_pos hB_pos hek hSk heSk
      (fun {P U} hU _ {u p} hsol ↦ hIH hU hsol)
      (fun {P U} hU _ {u p} hsol {η} hη ↦ hRat hU hsol hη)
    refine ⟨_, fun P ↦ mul_pos (Real.rpow_pos_of_pos (hB_pos P) _)
      (Real.rpow_pos_of_pos (by linarith [hMk_pos P]) _), _, he', _, hS', heS',
      fun {P U} hU {u p'} hsol ↦ hstep hU trivial hsol⟩

/-- Unconditional asymptotic `P_{n,1}` bound (`n \ge 2`) valid for all `P`. -/
theorem exists_limsup_timeAvg_planarNormP_one_succ_le {n : ℕ} (hn : 2 ≤ n) :
    ∃ M : DimensionlessITT → ℝ, (∀ P, 0 < M P) ∧
      ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
        ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
          {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
          IsPeriodicITTSolutionOn 2 P U u p → Set.Ici (0 : ℝ) ⊆ U →
            Filter.limsup (fun T ↦ timeAvg T (fun t ↦ planarNormP n 1 (u t)))
              Filter.atTop ≤ M P := by
  obtain ⟨M, hM, e, he, S, hS, hbd⟩ := exists_timeAvg_planarNormP_one_succ_le hn
  refine ⟨M, hM, fun {P U} hU {u p} hsol hsub ↦ ?_⟩
  obtain ⟨K, _, hK⟩ := hbd hU hsol
  exact limsup_timeAvg_rpow_transient
    (fun hT ↦ timeAvg_nonneg hT fun _ _ ↦ planarNormP_nonneg n 1 _)
    he (zero_lt_one.trans_le hS) fun hT ↦ hK hT fun _ hτ ↦ hsub hτ.1

end Papers.arxiv_2206_00414

end
