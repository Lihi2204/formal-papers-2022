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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2209_13576.Convolution
public import Papers.arxiv_2209_13576.Defs

import Mathlib.MeasureTheory.Integral.ExpDecay
import Papers.arxiv_2209_13576.MultiDimLevitan

/-!
# Compact-Support Convolutions and First-Order Linear ODE Applications

Formalization of Subsection 3.2, item 6 of B. Chaouchi, M. Kostić, and D. Velinov
(`arXiv:2209.13576v1`): Nawrocki convolution invariance for unbounded Levitan `N`-almost periodic
and uniformly Poisson stable functions, and the particular solution of `y'(x) = λ y(x) + f(x)`
for `Re(λ) < 0`.

## Main declarations

- `l1Conv_compactSupport_isLevitanNAlmostPeriodic`,
  `l1Conv_compactSupport_isUniformlyPoissonStable`: compact-support convolution invariance
  without boundedness assumptions.
- `firstOrderLinearODESol`, `firstOrderLinearODESol_def`, `firstOrderLinearODESol_apply`,
  `hasDerivAt_firstOrderLinearODESol`, `firstOrderLinearODESol_isUniformlyPoissonStable`,
  `firstOrderLinearODESol_isLevitanNAlmostPeriodic`: particular solution of the first-order
  linear ODE and its Poisson stability / Levitan `N`-almost periodicity.

## Source correspondence

- `main.tex` lines 794–813 (Subsection 3.2, item 6).
-/

public section

namespace Papers.arxiv_2209_13576

open Filter MeasureTheory Metric Set

/-! ### Application 3.2.6: Compact-Support Convolutions and First-Order Linear ODE -/

section NawrockiAndODE

private lemma compactSupport_swap_bound {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {h : EuclideanSpace ℝ (Fin n) → ℂ} (hsupp : HasCompactSupport h)
    {f : EuclideanSpace ℝ (Fin n) → X} (hf_cont : Continuous f)
    (t₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ closedBall t₀ r, ∀ u : EuclideanSpace ℝ (Fin n),
      ‖h u • f (t - u)‖ ≤ M * ‖h u‖ := by
  rcases hsupp.isCompact.isBounded.subset_closedBall 0 with ⟨L₀, hL₀⟩
  let L : ℝ := max L₀ 0
  have hL : tsupport h ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) L :=
    hL₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  rcases (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n))
    (‖t₀‖ + max r 0 + L)).exists_bound_of_continuousOn hf_cont.continuousOn with ⟨M₀, hM₀⟩
  refine ⟨max M₀ 0, le_max_right _ _, fun t ht u ↦ ?_⟩
  by_cases hu : u ∈ tsupport h
  · have ht_le : ‖t‖ ≤ ‖t₀‖ + max r 0 := by
      have h1 : ‖t - t₀‖ ≤ max r 0 := (mem_closedBall_iff_norm.mp ht).trans (le_max_left _ _)
      linarith [norm_le_norm_add_norm_sub' t t₀]
    have htu : t - u ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (‖t₀‖ + max r 0 + L) := by
      rw [mem_closedBall_zero_iff]
      exact (norm_sub_le t u).trans (add_le_add ht_le (mem_closedBall_zero_iff.mp (hL hu)))
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hM₀ _ htu).trans (le_max_left _ _)) (norm_nonneg (h u))
  · simp [image_eq_zero_of_notMem_tsupport hu]

private lemma integrable_l1Conv_swap_of_hasCompactSupport {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {h : EuclideanSpace ℝ (Fin n) → ℂ}
    (hh : Integrable h volume) (hsupp : HasCompactSupport h)
    {f : EuclideanSpace ℝ (Fin n) → X} (hf_cont : Continuous f)
    (t : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦ h u • f (t - u)) volume := by
  rcases compactSupport_swap_bound hsupp hf_cont t 0 with ⟨M, _, hM⟩
  have hmeas : AEStronglyMeasurable (fun u ↦ h u • f (t - u)) volume :=
    hh.aestronglyMeasurable.smul
      (hf_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  exact (hh.norm.const_mul M).mono' hmeas (Eventually.of_forall (hM t (mem_closedBall_self le_rfl)))

private lemma continuous_l1Conv_of_hasCompactSupport {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {h : EuclideanSpace ℝ (Fin n) → ℂ}
    (hh : Integrable h volume) (hsupp : HasCompactSupport h)
    {f : EuclideanSpace ℝ (Fin n) → X} (hf_cont : Continuous f) :
    Continuous (l1Conv h f) := by
  rw [continuous_iff_continuousAt]; intro t₀
  rw [show l1Conv h f = fun t ↦ ∫ u : EuclideanSpace ℝ (Fin n), h u • f (t - u) from
    funext (l1Conv_eq_swap h f)]
  rcases compactSupport_swap_bound hsupp hf_cont t₀ 1 with ⟨M, _, hM⟩
  have hcontOn : ContinuousOn (fun t ↦ ∫ u : EuclideanSpace ℝ (Fin n), h u • f (t - u))
      (closedBall t₀ 1) :=
    continuousOn_of_dominated (bound := fun u ↦ M * ‖h u‖)
      (fun t _ ↦ hh.aestronglyMeasurable.smul
        (hf_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (fun t ht ↦ Eventually.of_forall (hM t ht)) (hh.norm.const_mul M)
      (Eventually.of_forall fun u ↦
        (continuous_const.smul (hf_cont.comp (continuous_id.sub continuous_const))).continuousOn)
  exact hcontOn.continuousAt (closedBall_mem_nhds t₀ zero_lt_one)

private lemma exists_ball_shift_bound_l1Conv_of_hasCompactSupport {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {h : EuclideanSpace ℝ (Fin n) → ℂ}
    (hh : Integrable h volume) (hsupp : HasCompactSupport h)
    {f : EuclideanSpace ℝ (Fin n) → X} (hf_cont : Continuous f)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hcK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℝ, 0 < N ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ τ : EuclideanSpace ℝ (Fin n),
      (∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) N, ‖f (w + τ) - f w‖ ≤ δ) →
      ∀ t ∈ K, ‖l1Conv h f (t + τ) - l1Conv h f t‖ ≤ ε := by
  rcases hcK.isBounded.subset_closedBall 0 with ⟨M₀, hM₀⟩
  rcases hsupp.isCompact.isBounded.subset_closedBall 0 with ⟨L₀, hL₀⟩
  let M : ℝ := max M₀ 0; let L : ℝ := max L₀ 0
  have hL : tsupport h ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) L :=
    hL₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  let I : ℝ := ∫ u : EuclideanSpace ℝ (Fin n), ‖h u‖
  have hI_nonneg : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  let δ : ℝ := ε / (I + 1)
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  refine ⟨M + L + 1, by positivity, δ, hδ_pos, fun τ hτ t ht ↦ ?_⟩
  have ht_le : ‖t‖ ≤ M := (mem_closedBall_zero_iff.mp (hM₀ ht)).trans (le_max_left _ _)
  have hint1 : Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦ h u • f ((t - u) + τ)) volume :=
    integrable_l1Conv_swap_of_hasCompactSupport hh hsupp
      (hf_cont.comp (continuous_id.fun_add continuous_const)) t
  have hint2 := integrable_l1Conv_swap_of_hasCompactSupport hh hsupp hf_cont t
  have hshift_eq : l1Conv h f (t + τ) =
      ∫ u : EuclideanSpace ℝ (Fin n), h u • f ((t - u) + τ) := by
    rw [l1Conv_eq_swap]
    exact integral_congr_ae (Eventually.of_forall fun u ↦ by
      dsimp only; rw [add_sub_right_comm t τ u])
  have hd_eq : (fun u ↦ h u • f ((t - u) + τ) - h u • f (t - u)) =
      fun u ↦ h u • (f ((t - u) + τ) - f (t - u)) := funext fun u ↦ (smul_sub (h u) _ _).symm
  rw [hshift_eq, l1Conv_eq_swap, ← integral_sub hint1 hint2, hd_eq]
  have hint_norm : Integrable (fun u ↦ ‖h u • (f ((t - u) + τ) - f (t - u))‖) volume := by
    rw [← funext fun u ↦ congr_arg Norm.norm (congr_fun hd_eq u)]; exact (hint1.sub hint2).norm
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hint_norm (hh.norm.const_mul δ)
    fun u ↦ ?_).trans ((integral_const_mul δ _).le.trans ?_))
  · by_cases hu : u ∈ tsupport h
    · have hu_le : ‖u‖ ≤ L := mem_closedBall_zero_iff.mp (hL hu)
      have htu : t - u ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (M + L + 1) := by
        rw [mem_closedBall_zero_iff]; linarith [norm_sub_le t u]
      rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hτ _ htu) (norm_nonneg (h u))
    · simp [image_eq_zero_of_notMem_tsupport hu]
  · dsimp only [δ, I]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith

/-- Nawrocki convolution invariance (`main.tex:797`): for integrable `h` with compact support and
ANY continuous Levitan `N`-almost periodic function `f` (not necessarily bounded), `l1Conv h f` is
continuous and Levitan `N`-almost periodic. -/
theorem l1Conv_compactSupport_isLevitanNAlmostPeriodic {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {h : EuclideanSpace ℝ (Fin n) → ℂ}
    (hh : Integrable h volume) (hsupp : HasCompactSupport h)
    {f : EuclideanSpace ℝ (Fin n) → X} (hf_ap : IsLevitanNAlmostPeriodic f) :
    Continuous (l1Conv h f) ∧ IsLevitanNAlmostPeriodic (l1Conv h f) := by
  rcases isLevitanNAlmostPeriodicType1_iff.mp (isLevitanNAlmostPeriodic_iff_type1.mp hf_ap) with
    ⟨hf_cont, freqs, hfreqs⟩
  have hH_cont := continuous_l1Conv_of_hasCompactSupport hh hsupp hf_cont
  refine ⟨hH_cont, isLevitanNAlmostPeriodic_iff_type1.mpr (isLevitanNAlmostPeriodicType1_iff.mpr
    ⟨hH_cont, freqs, fun N _ ε hε ↦ ?_⟩)⟩
  rcases exists_ball_shift_bound_l1Conv_of_hasCompactSupport hh hsupp hf_cont
    (isCompact_closedBall 0 N) hε with ⟨N', hN', δ', hδ', hshift⟩
  rcases hfreqs N' hN' δ' hδ' with ⟨k, hk, δ, hδ, hτ⟩
  refine ⟨k, hk, δ, hδ, fun τ hm ↦ mem_almostPeriodSet_iff.mpr fun t ht ↦ ?_⟩
  exact hshift τ (fun w hw ↦ mem_almostPeriodSet_iff.mp (hτ τ hm) w
    (mem_closedBall_zero_iff.mp hw)) t (mem_closedBall_zero_iff.mpr ht)

/-- Nawrocki convolution invariance (`main.tex:797`): for integrable `h` with compact support and
ANY continuous uniformly Poisson stable function `f` (not necessarily bounded), `l1Conv h f` is
continuous and uniformly Poisson stable. -/
theorem l1Conv_compactSupport_isUniformlyPoissonStable {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {h : EuclideanSpace ℝ (Fin n) → ℂ}
    (hh : Integrable h volume) (hsupp : HasCompactSupport h)
    {f : EuclideanSpace ℝ (Fin n) → X} (hf_ps : IsUniformlyPoissonStable f) :
    Continuous (l1Conv h f) ∧ IsUniformlyPoissonStable (l1Conv h f) := by
  rcases isUniformlyPoissonStable_iff.mp hf_ps with ⟨hf_cont, τ, hnorm, hconv⟩
  have hH_cont := continuous_l1Conv_of_hasCompactSupport hh hsupp hf_cont
  refine ⟨hH_cont, isUniformlyPoissonStable_iff.mpr ⟨hH_cont, τ, hnorm, fun K hcK ε hε ↦ ?_⟩⟩
  rcases exists_ball_shift_bound_l1Conv_of_hasCompactSupport hh hsupp hf_cont hcK hε with
    ⟨N, _, δ, hδ, hshift⟩
  rcases hconv (closedBall 0 N) (isCompact_closedBall 0 N) δ hδ with ⟨k₀, hk₀⟩
  exact ⟨k₀, fun k hk t ht ↦ hshift (τ k) (hk₀ k hk) t ht⟩

/-- Particular solution `y(x) = ∫_{-∞}^x exp(λ (x - s)) f(s) ds` of the first-order linear ODE
`y'(x) = λ y(x) + f(x)` for `Re(λ) < 0` (`main.tex:807-812`). -/
noncomputable def firstOrderLinearODESol (lam : ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ s in Set.Iic x, Complex.exp (lam * ((x - s : ℝ) : ℂ)) * f s

/-- Function-level definitional formula for `firstOrderLinearODESol`. -/
theorem firstOrderLinearODESol_def (lam : ℂ) (f : ℝ → ℂ) :
    firstOrderLinearODESol lam f =
      fun x : ℝ ↦ ∫ s in Set.Iic x, Complex.exp (lam * ((x - s : ℝ) : ℂ)) * f s := by rfl

/-- Pointwise evaluation formula for `firstOrderLinearODESol`. -/
@[simp] theorem firstOrderLinearODESol_apply (lam : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    firstOrderLinearODESol lam f x =
      ∫ s in Set.Iic x, Complex.exp (lam * ((x - s : ℝ) : ℂ)) * f s := by rfl

private lemma integrableOn_exp_neg_mul_Iic {lam : ℂ} (hlam : lam.re < 0) {f : ℝ → ℂ}
    (hf_bdd : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) (hf_cont : Continuous f) (x : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Complex.exp (-lam * (s : ℂ)) * f s) (Set.Iic x) volume := by
  rcases hf_bdd with ⟨C₀, hC₀⟩; let C : ℝ := max C₀ 0
  have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
    (LinearIsometryEquiv.neg ℝ (E := ℝ)).measurePreserving
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ Complex.exp (-lam * (s : ℂ)) * f s)
      (volume.restrict (Set.Iic x)) :=
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      hf_cont).aestronglyMeasurable.restrict
  have hexp := exp_neg_integrableOn_Ioi (-x) (neg_pos.mpr hlam)
  rw [← integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)] at hexp
  have hint_neg : IntegrableOn (fun u : ℝ ↦ C * Real.exp (lam.re * u)) (Set.Ici (-x)) volume := by
    change Integrable _ _; simpa only [neg_neg, neg_mul] using hexp.const_mul C
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' (Set.Iic x) = Set.Ici (-x) := by ext u; simp
  let e := MeasurableEquiv.neg ℝ
  have hdom : IntegrableOn (fun s : ℝ ↦ C * Real.exp (-lam.re * s)) (Set.Iic x) volume :=
    (hmp.integrableOn_comp_preimage e.measurableEmbedding (s := Set.Iic x)).mp
      (by simpa only [Function.comp_def, e, MeasurableEquiv.neg_apply, hpre, mul_neg, neg_mul,
        neg_neg] using hint_neg)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with s _
  rw [norm_mul, Complex.norm_exp, show (-lam * (s : ℂ)).re = -lam.re * s by simp [neg_mul],
    mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC₀ s).trans (le_max_left _ _)) (Real.exp_pos _).le

/-- Differentiation of `firstOrderLinearODESol`: for `Re(λ) < 0` and bounded continuous `f`,
`y(x) = firstOrderLinearODESol lam f x` solves `y'(x) = λ y(x) + f(x)` everywhere on `ℝ`
(`main.tex:807-812`). -/
theorem hasDerivAt_firstOrderLinearODESol {lam : ℂ} (hlam : lam.re < 0) {f : ℝ → ℂ}
    (hf_bdd : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) (hf_cont : Continuous f) (x : ℝ) :
    HasDerivAt (firstOrderLinearODESol lam f)
      (lam * firstOrderLinearODESol lam f x + f x) x := by
  let g : ℝ → ℂ := fun s ↦ Complex.exp (-lam * (s : ℂ)) * f s
  let H : ℝ → ℂ := fun y ↦ ∫ s in Set.Iic y, g s
  have hg_cont : Continuous g :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul hf_cont
  have hsol_eq : firstOrderLinearODESol lam f =
      fun y : ℝ ↦ Complex.exp (lam * (y : ℂ)) * H y := by
    ext y; rw [firstOrderLinearODESol_apply, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
    simp only [g, Complex.ofReal_sub, mul_sub, Complex.exp_sub, neg_mul, Complex.exp_neg]; ring
  let a : ℝ := x - 1
  have hH_loc : ∀ y ∈ Set.Ioo (x - 1) (x + 1),
      H y = (∫ s in Set.Iic a, g s) + ∫ s in a..y, g s := fun y hy ↦ by
    have hunion : Set.Iic y = Set.Iic a ∪ Set.Ioc a y := by
      ext s; simp only [mem_Iic, mem_union, mem_Ioc]; constructor <;> intro h
      · rcases le_or_gt s a with hsa | hsa; exacts [Or.inl hsa, Or.inr ⟨hsa, h⟩]
      · rcases h with h1 | h2; exacts [h1.trans hy.1.le, h2.2]
    have hdisj : Disjoint (Set.Iic a) (Set.Ioc a y) :=
      Set.disjoint_left.mpr fun s hs1 hs2 ↦ not_lt_of_ge (mem_Iic.mp hs1) (mem_Ioc.mp hs2).1
    have hint_a := integrableOn_exp_neg_mul_Iic hlam hf_bdd hf_cont a
    rw [show H y = ∫ s in Set.Iic y, g s from rfl, hunion,
      setIntegral_union hdisj measurableSet_Ioc hint_a (hg_cont.intervalIntegrable a y).1,
      intervalIntegral.integral_of_le hy.1.le]
  have hH_deriv : HasDerivAt H (g x) x :=
    ((hg_cont.integral_hasStrictDerivAt a x).hasDerivAt.const_add _).congr_of_eventuallyEq
      (Eventually.mono (Ioo_mem_nhds (by linarith) (by linarith)) hH_loc)
  have hexp_deriv : HasDerivAt (fun y : ℝ ↦ Complex.exp (lam * (y : ℂ)))
      (lam * Complex.exp (lam * (x : ℂ))) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ lam * (y : ℂ)) lam x := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul lam
    exact ((Complex.hasDerivAt_exp (lam * (x : ℂ))).scomp x hlin).congr_deriv
      (by simp [smul_eq_mul])
  rw [hsol_eq]; refine (hexp_deriv.mul hH_deriv).congr_deriv ?_
  have hcancel : Complex.exp (lam * (x : ℂ)) * g x = f x := by
    simp only [g, neg_mul]
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  dsimp only; rw [hcancel]; ring

private def oneLinearPMap : ℂ →ₗ.[ℂ] ℂ where
  domain := ⊤
  toFun := LinearMap.id.comp (⊤ : Submodule ℂ ℂ).subtype

private lemma isClosed_oneLinearPMap : oneLinearPMap.IsClosed := by
  have heq : (oneLinearPMap.graph : Set (ℂ × ℂ)) = {p | p.2 = p.1} := by
    ext ⟨x, y⟩; simp [LinearPMap.mem_graph_iff, oneLinearPMap, eq_comm]
  change _root_.IsClosed (oneLinearPMap.graph : Set (ℂ × ℂ))
  exact heq ▸ isClosed_eq continuous_snd continuous_fst

private lemma linearPMapRel_oneLinearPMap : linearPMapRel oneLinearPMap = idRel ℂ := by
  ext ⟨x, y⟩; simp [oneLinearPMap]

private noncomputable def odeResOp (lam : ℂ) (s : ℝ) : ℂ →L[ℂ] ℂ :=
  Complex.exp (lam * (s : ℂ)) • ContinuousLinearMap.id ℂ ℂ

private lemma odeResOp_continuousOn (lam : ℂ) (x : ℂ) :
    ContinuousOn (fun s : ℝ ↦ odeResOp lam s x) (Set.Ioi 0) :=
  ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
    continuous_const).continuousOn

private lemma odeResOp_eq_infiniteConvProduct (lam : ℂ) (f : ℝ → ℂ)
    (t : EuclideanSpace ℝ (Fin 1)) :
    infiniteConvProduct (odeResOp lam) (fun u : EuclideanSpace ℝ (Fin 1) ↦ f (u 0)) t =
      firstOrderLinearODESol lam f (t 0) := by
  rw [infiniteConvProduct_apply, firstOrderLinearODESol_apply]
  exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by simp [odeResOp, Complex.ofReal_sub]

private lemma integrableOn_norm_odeResOp {lam : ℂ} (hlam : lam.re < 0) :
    IntegrableOn (fun s : ℝ ↦ ‖odeResOp lam s‖) (Set.Ioi 0) volume := by
  have heq : (fun s : ℝ ↦ ‖odeResOp lam s‖) = fun s ↦ Real.exp (-(-lam.re) * s) :=
    funext fun s ↦ by simp [odeResOp, norm_smul, Complex.norm_exp]
  rw [heq]; exact exp_neg_integrableOn_Ioi 0 (neg_pos.mpr hlam)

/-- For `Re(λ) < 0` and bounded continuous uniformly Poisson stable `f`, the particular ODE
solution `firstOrderLinearODESol lam f` is bounded and uniformly Poisson stable on `ℝ`
(`main.tex:807-812`). -/
theorem firstOrderLinearODESol_isUniformlyPoissonStable {lam : ℂ} (hlam : lam.re < 0) {f : ℝ → ℂ}
    (hf_bdd : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C)
    (hf_ps : IsUniformlyPoissonStable (fun t : EuclideanSpace ℝ (Fin 1) ↦ f (t 0))) :
    (∃ C : ℝ, ∀ x, ‖firstOrderLinearODESol lam f x‖ ≤ C) ∧
      IsUniformlyPoissonStable (fun t : EuclideanSpace ℝ (Fin 1) ↦
        firstOrderLinearODESol lam f (t 0)) := by
  let F : EuclideanSpace ℝ (Fin 1) → ℂ := fun t ↦ f (t 0)
  have hF_bdd : ∃ C : ℝ, ∀ t, ‖F t‖ ≤ C := let ⟨C, hC⟩ := hf_bdd; ⟨C, fun t ↦ hC (t 0)⟩
  have hrel : smulRel (Y := ℂ) (1 : ℂ) = idRel ℂ := by rw [smulRel_def, idRel_def]; simp
  have hF_cont := (isUniformlyPoissonStable_iff.mp hf_ps).1
  have hF_ur : IsBebutovUniformlyRecurrent univ univ id (fun _ _ _ ↦ 1) ({univ} : Set (Set Unit))
      (linearPMapRel oneLinearPMap) (fun K _ ↦ supContinuousPseudometric univ K)
      (fun t _ ↦ F t) := by
    rw [linearPMapRel_oneLinearPMap, ← hrel]
    exact (isUniformlyPoissonCStable_iff_bebutov hF_cont).mp
      (isUniformlyPoissonCStable_univ_one_iff.mpr hf_ps)
  rcases infiniteConvProduct_bebutovUniformlyRecurrent isClosed_oneLinearPMap
    (odeResOp_continuousOn lam) (fun _ _ _ _ ↦ ⟨Submodule.mem_top, rfl⟩)
    (integrableOn_norm_odeResOp hlam) hF_bdd hF_cont (fun _ ↦ Submodule.mem_top) hF_bdd hF_ur
    with ⟨⟨C, hC⟩, hconv_cont, _, hconv_ur⟩
  have hconv_eq : (fun t ↦ infiniteConvProduct (odeResOp lam) F t) =
      fun t ↦ firstOrderLinearODESol lam f (t 0) :=
    funext (odeResOp_eq_infiniteConvProduct lam f)
  have hC' : ∀ x : ℝ, ‖firstOrderLinearODESol lam f x‖ ≤ C := fun x ↦ by
    have := hC (WithLp.toLp 2 fun _ : Fin 1 ↦ x); rwa [odeResOp_eq_infiniteConvProduct] at this
  have hconv_ps1 : IsUniformlyPoissonCStable (univ : Set (EuclideanSpace ℝ (Fin 1))) 1
      (infiniteConvProduct (odeResOp lam) F) :=
    (isUniformlyPoissonCStable_iff_bebutov hconv_cont).mpr
      (by rwa [hrel, ← linearPMapRel_oneLinearPMap])
  exact ⟨⟨C, hC'⟩, hconv_eq ▸ isUniformlyPoissonCStable_univ_one_iff.mp hconv_ps1⟩

/-- For `Re(λ) < 0` and bounded continuous Levitan `N`-almost periodic `f`, the particular ODE
solution `firstOrderLinearODESol lam f` is bounded, continuous, and Levitan `N`-almost periodic on
`ℝ` (`main.tex:807-812`). -/
theorem firstOrderLinearODESol_isLevitanNAlmostPeriodic {lam : ℂ} (hlam : lam.re < 0) {f : ℝ → ℂ}
    (hf_bdd : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C)
    (hf_ap : IsLevitanNAlmostPeriodic (fun t : EuclideanSpace ℝ (Fin 1) ↦ f (t 0))) :
    (∃ C : ℝ, ∀ x, ‖firstOrderLinearODESol lam f x‖ ≤ C) ∧
      Continuous (firstOrderLinearODESol lam f) ∧
      IsLevitanNAlmostPeriodic (fun t : EuclideanSpace ℝ (Fin 1) ↦
        firstOrderLinearODESol lam f (t 0)) := by
  let F : EuclideanSpace ℝ (Fin 1) → ℂ := fun t ↦ f (t 0)
  have hF_bdd : ∃ C : ℝ, ∀ t, ‖F t‖ ≤ C := let ⟨C, hC⟩ := hf_bdd; ⟨C, fun t ↦ hC (t 0)⟩
  rcases infiniteConvProduct_isLevitanNAlmostPeriodic (odeResOp_continuousOn lam)
    (integrableOn_norm_odeResOp hlam) hF_bdd hf_ap with ⟨⟨C, hC⟩, hconv_cont, hconv_ap⟩
  have hconv_eq : (fun t ↦ infiniteConvProduct (odeResOp lam) F t) =
      fun t ↦ firstOrderLinearODESol lam f (t 0) :=
    funext (odeResOp_eq_infiniteConvProduct lam f)
  have hC' : ∀ x : ℝ, ‖firstOrderLinearODESol lam f x‖ ≤ C := fun x ↦ by
    have := hC (WithLp.toLp 2 fun _ : Fin 1 ↦ x); rwa [odeResOp_eq_infiniteConvProduct] at this
  have hcont_f : Continuous (firstOrderLinearODESol lam f) := by
    have hcomp : Continuous (fun s : ℝ ↦
        infiniteConvProduct (odeResOp lam) F (WithLp.toLp 2 fun _ : Fin 1 ↦ s)) :=
      hconv_cont.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
        (continuous_pi fun _ ↦ continuous_id))
    have heq' : (fun s : ℝ ↦
        infiniteConvProduct (odeResOp lam) F (WithLp.toLp 2 fun _ : Fin 1 ↦ s)) =
        firstOrderLinearODESol lam f := by
      ext s; exact odeResOp_eq_infiniteConvProduct lam f (WithLp.toLp 2 fun _ ↦ s)
    exact heq' ▸ hcomp
  exact ⟨⟨C, hC'⟩, hcont_f, hconv_eq ▸ hconv_ap⟩

end NawrockiAndODE

end Papers.arxiv_2209_13576
