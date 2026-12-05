module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes O. Royset, "Consistent
   approximations in composite optimization", arXiv:2201.05250,
   https://arxiv.org/abs/2201.05250, DOI: https://doi.org/10.1007/s10107-022-01909-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_05250.QuantitativeRates
public import PaperLib.Optimization.FirstOrder.SemismoothSimplex

import PaperLib.Analysis.Approximation.SoftplusNetwork.Activation

/-!
# Quantitative Solution-Error Examples in Composite Optimization

Formalizes the compiled quantitative composite approximation examples in Section 6 of Johannes O.
Royset, *Consistent approximations in composite optimization* (`arXiv:2201.05250`, lines 935–1072).

## Main declarations
- Goal (`eGoal2`): `goalOuter`, `smoothGoalOuter`, `exists_goalOpt_approxSolSet_excess_le`.
- Simplex DRO (`eDistr2`): `droOuter`, `exists_dro_approxSolSet_excess_le`.
- Augmented Lagrangian (`eAug2`): `augLagTargetOuter`, `augLagApproxOuter`, `tailInfNorm`,
  `augLag_approxSolSet_excess_le`.
- Exact `L₁` penalty (`eExact`): `exactPenOuter`, `tendstoGamma_exactPenOuter`,
  `exactPen_isConsistentApprox`, `exactPen_approxSolSet_inter_subset`.
- Homotopy (`eHomotopy2`): `homotopyInitProj`, `homotopyTargetOuter`, `homotopyApproxOuter`,
  `homotopyRateConst`, `homotopy_approxSolSet_excess_le`.
- Errata repairs: goal smoothing and simplex DRO use single-function `InGamma0` stability (with
  `ρ ≤ 0` handled directly on `Optimization.stdSimplex`); augmented Lagrangian guards `0 < θ`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2201_05250
open Filter Set Topology VariationalAnalysis
open scoped ENNReal NNReal Pointwise InnerProductSpace
variable {n m : ℕ}
/-! ### Shared Convexity and Solution-Excess Helpers -/
private lemma continuous_coord (i : Fin m) :
    Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp i) := PiLp.continuous_apply 2 _ i
private lemma continuous_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  revert hf; exact s.induction_on (fun _ ↦ continuous_const) fun i t hit ih hf ↦ by
    simp_rw [Finset.sum_insert hit]
    exact (hf i (Finset.mem_insert_self i t)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
private lemma convexOn_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E] (s : Finset ι)
    {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) :=
  ⟨convex_univ, fun _ _ _ _ _ _ ha hb hab ↦ by
    dsimp only [smul_eq_mul]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi ↦ (hf i hi).2 trivial trivial ha hb hab⟩
private lemma inner_smul_single_right (v : EuclideanSpace ℝ (Fin m)) (j : Fin m) (t : ℝ) :
    ⟪v, t • EuclideanSpace.single j (1 : ℝ)⟫_ℝ = t * v.ofLp j := by
  rw [inner_smul_right, EuclideanSpace.inner_single_right]; simp
private lemma sum_univ_eq_add_erase (i0 : Fin m) (g : Fin m → ℝ) : ∑ i : Fin m, g i =
    g i0 + ∑ i ∈ Finset.univ.erase i0, g i := (Finset.add_sum_erase _ g (Finset.mem_univ i0)).symm
private lemma inGamma0_coe_of_continuous_convexOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] {f : E → ℝ} (hcont : Continuous f) (hconv : ConvexOn ℝ Set.univ f) :
    InGamma0 (fun z ↦ (f z : EReal)) :=
  ⟨⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩,
    (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous,
    fun ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ _ _ ha hb hab ↦ EReal.coe_le_coe_iff.2 <|
      (hconv.2 trivial trivial ha hb hab).trans
        (add_le_add (mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.1 h₁) ha)
          (mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.1 h₂) hb))⟩
private lemma inGamma0_comp_continuousLinearMap {E₁ E₂ : Type*} [AddCommMonoid E₁] [Module ℝ E₁]
    [TopologicalSpace E₁] [AddCommMonoid E₂] [Module ℝ E₂] [TopologicalSpace E₂] {g : E₂ → EReal}
    (hg : InGamma0 g) (L : E₁ →L[ℝ] E₂) (hdom : ∃ x₀, g (L x₀) ≠ ⊤) : InGamma0 (fun x ↦ g (L x)) :=
  ⟨⟨fun x ↦ hg.ne_bot (L x), hdom⟩, hg.lowerSemicontinuous.comp L.continuous,
    fun ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ _ _ ha hb hab ↦ by
      simpa only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, map_add, map_smul] using
        hg.convex_epigraph (x := (L x₁, t₁)) (y := (L x₂, t₂)) h₁ h₂ ha hb hab⟩
/-- Under `IsCompositeProblem X h F`, `approxSolSet (compositeOptMap X h F) ε` is closed. -/
theorem isClosed_approxSolSet_compositeOptMap {X : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin m) → EReal} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hp : IsCompositeProblem X h F) (ε : ℝ) :
    IsClosed (approxSolSet (compositeOptMap X h F) ε) := by
  rw [← isSeqClosed_iff_isClosed]; intro pSeq p hpSeq hlim; choose qSeq hq_mem hq_ball using hpSeq
  obtain ⟨q, hq_cl, φ, hφ, hq_lim⟩ := (isCompact_closedBall 0 ε).tendsto_subseq hq_ball
  exact ⟨q, (isClosed_setValuedGraph_compositeOptMap hp).mem_of_tendsto
    ((hlim.comp hφ.tendsto_atTop).prodMk_nhds hq_lim) (Eventually.of_forall fun k ↦ hq_mem (φ k)),
    hq_cl⟩
private lemma composite_sol_excess_le_of_subdiff_excess {X : Set (EuclideanSpace ℝ (Fin n))}
    {hν h : EuclideanSpace ℝ (Fin m) → EReal}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {δ ε ρ b : ℝ}
    (hp : IsCompositeProblem X h F) (hδ0 : 0 ≤ δ) (hδρ : δ ≤ ρ) (hb0 : 0 ≤ b) (hε : δ + b ≤ ε)
    (hs : Metric.truncEdistExcess (2 * ρ) (setValuedGraph (innerLimitingSubdiff hν))
      (setValuedGraph (innerLimitingSubdiff h)) ≤ ENNReal.ofReal b) :
    Metric.truncEdistExcess ρ (approxSolSet (compositeOptMap X hν F) δ)
      (approxSolSet (compositeOptMap X h F) ε) ≤ ENNReal.ofReal b :=
  truncEdistExcess_approxSolSet_compositeOptMap_le_of_le_ofReal hp hδ0 hδρ hb0 hε <|
    (truncEdistExcess_setValuedGraph_compositeOptMap_le_of_same_inner hp (hδ0.trans hδρ)).trans hs
/-! ### Goal Optimization Smoothing Rate -/
/-- Piecewise-linear goal outer function `h(z) = ∑ i, α_i max(0, z_i - τ_i)` on `ℝ^m`. -/
def goalOuter (α τ : Fin m → ℝ) (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i, α i * max 0 (z.ofLp i - τ i)
/-- Definitional unfolding of `goalOuter`. -/
theorem goalOuter_def (α τ : Fin m → ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    goalOuter α τ z = ∑ i, α i * max 0 (z.ofLp i - τ i) := rfl
/-- Entropic-softplus smoothed goal outer function `∑ i, α_i θ⁻¹ ln(1 + exp(θ(z_i - τ_i)))`. -/
def smoothGoalOuter (α τ : Fin m → ℝ) (θ : ℝ) (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i, α i * (θ⁻¹ * Real.log (1 + Real.exp (θ * (z.ofLp i - τ i))))
/-- Definitional unfolding of `smoothGoalOuter`. -/
theorem smoothGoalOuter_def (α τ : Fin m → ℝ) (θ : ℝ) (z) : smoothGoalOuter α τ θ z =
    ∑ i, α i * (θ⁻¹ * Real.log (1 + Real.exp (θ * (z.ofLp i - τ i)))) := rfl
/-- For nonnegative weights `α_i ≥ 0`, `goalOuter α τ` coerces to a functional in `InGamma0`. -/
theorem inGamma0_goalOuter {α τ : Fin m → ℝ} (hα : ∀ i, 0 ≤ α i) :
    InGamma0 (fun z ↦ (goalOuter α τ z : EReal)) := by
  refine inGamma0_coe_of_continuous_convexOn (continuous_sum _ fun i _ ↦ continuous_const.mul
    (continuous_const.max ((continuous_coord i).sub continuous_const))) (convexOn_sum _ fun i _ ↦
    ConvexOn.smul (hα i) <| ConvexOn.sup ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp⟩
      ⟨convex_univ, fun _ _ _ _ _ _ _ _ hab ↦ ?_⟩)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith [congrArg (· * τ i) hab]
/-- For `α_i ≥ 0` and `θ > 0`, `smoothGoalOuter α τ θ` coerces to a functional in `InGamma0`. -/
theorem inGamma0_smoothGoalOuter {α τ : Fin m → ℝ} {θ : ℝ} (hα : ∀ i, 0 ≤ α i) (hθ : 0 < θ) :
    InGamma0 (fun z ↦ (smoothGoalOuter α τ θ z : EReal)) := by
  rw [show smoothGoalOuter α τ θ = fun z ↦ ∑ i, (α i * θ⁻¹) * Real.softplus (θ * (z.ofLp i - τ i))
    by ext z; simp only [smoothGoalOuter_def, Real.softplus_def, mul_assoc]]
  refine inGamma0_coe_of_continuous_convexOn (continuous_sum _ fun i _ ↦ continuous_const.mul
    (Real.continuous_softplus.comp
      (continuous_const.mul ((continuous_coord i).sub continuous_const))))
    (convexOn_sum _ fun i _ ↦ ConvexOn.smul (mul_nonneg (hα i) (inv_nonneg.2 hθ.le)) ?_)
  exact Real.convexOn_softplus.comp_affineMap (AffineMap.mk' (fun z ↦ θ * (z.ofLp i - τ i))
    (θ • (EuclideanSpace.proj i).toLinearMap) 0 fun z ↦ by simp; ring)
/-- Uniform error `|smoothGoalOuter α τ θ z - goalOuter α τ z| ≤ (ln 2 ∑ α_i) / θ` for `θ > 0`. -/
theorem abs_smoothGoalOuter_sub_goalOuter_le {α τ : Fin m → ℝ} {θ : ℝ}
    (hα : ∀ i, 0 ≤ α i) (hθ : 0 < θ) (z : EuclideanSpace ℝ (Fin m)) :
    |smoothGoalOuter α τ θ z - goalOuter α τ z| ≤ (Real.log 2 * ∑ i, α i) / θ := by
  rw [show smoothGoalOuter α τ θ z = ∑ i, α i * Real.rescaledSoftplus θ (z.ofLp i - τ i) by
    simp only [smoothGoalOuter_def, Real.rescaledSoftplus_def, Real.softplus_def],
    goalOuter_def, ← Finset.sum_sub_distrib]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (g := fun i ↦ α i * (Real.log 2 / θ)) fun i _ ↦ ?_)).trans_eq
    (by rw [← Finset.sum_mul]; ring)
  rw [← Real.relu_def, ← mul_sub, abs_mul, abs_of_nonneg (hα i)]
  exact mul_le_mul_of_nonneg_left (Real.abs_rescaledSoftplus_sub_relu_le hθ _) (hα i)
/-- Epigraph origin-distance bound for `goalOuter` and `smoothGoalOuter` at `z_i = min(0, τ_i)`. -/
theorem goalOuter_epigraph_origin_dist_lt {α τ : Fin m → ℝ} {θ ρ : ℝ} (hα : ∀ i, 0 ≤ α i)
    (hθ : 0 < θ) (hρ : (1 / 2 : ℝ) * max (Real.sqrt (∑ i, min 0 (τ i) ^ 2))
      ((Real.log 2 * ∑ i, α i) / θ) < ρ) :
    max (Metric.infDist 0 (epigraph (fun z ↦ (smoothGoalOuter α τ θ z : EReal))))
      (Metric.infDist 0 (epigraph (fun z ↦ (goalOuter α τ z : EReal)))) < 2 * ρ := by
  let z₀ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ min 0 (τ i))
  have hz₀n : ‖z₀‖ = Real.sqrt (∑ i, min 0 (τ i) ^ 2) := by rw [EuclideanSpace.norm_eq]; simp [z₀]
  have hz₀_goal : goalOuter α τ z₀ = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [max_eq_left (sub_nonpos.2 (min_le_right 0 (τ i))), mul_zero]
  have h_epi1 : (z₀, (0 : ℝ)) ∈ epigraph (fun z ↦ (goalOuter α τ z : EReal)) :=
    mem_epigraph_iff.2 (by change (goalOuter α τ z₀ : EReal) ≤ (0 : ℝ); rw [hz₀_goal])
  have h_epi2 : (z₀, smoothGoalOuter α τ θ z₀) ∈
      epigraph (fun z ↦ (smoothGoalOuter α τ θ z : EReal)) := mem_epigraph_iff.2 le_rfl
  have hd1 : Metric.infDist 0 (epigraph (fun z ↦ (goalOuter α τ z : EReal))) ≤
      Real.sqrt (∑ i, min 0 (τ i) ^ 2) := (Metric.infDist_le_dist_of_mem h_epi1).trans_eq <| by
    rw [dist_zero_left, Prod.norm_def]; dsimp only
    rw [hz₀n, norm_zero, max_eq_left (Real.sqrt_nonneg _)]
  have hd2 : Metric.infDist 0 (epigraph (fun z ↦ (smoothGoalOuter α τ θ z : EReal))) ≤
      max (Real.sqrt (∑ i, min 0 (τ i) ^ 2)) ((Real.log 2 * ∑ i, α i) / θ) :=
    (Metric.infDist_le_dist_of_mem h_epi2).trans (by
      rw [dist_zero_left, Prod.norm_def]; dsimp only; rw [hz₀n, Real.norm_eq_abs]
      exact max_le_max le_rfl
        (by simpa [hz₀_goal] using abs_smoothGoalOuter_sub_goalOuter_le (τ := τ) hα hθ z₀))
  exact (max_le hd2 (hd1.trans (le_max_left _ _))).trans_lt (by linarith)
/-- Quantitative `O(1 / √θ)` approximate-solution excess bound for entropic-softplus smoothing. -/
theorem exists_goalOpt_approxSolSet_excess_le {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {α τ : Fin m → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hp : IsCompositeProblem X (fun z ↦ (goalOuter α τ z : EReal)) F) (ρ : ℝ) :
    ∃ β ≥ (0 : ℝ), ∀ {θ δ ε : ℝ}, 0 < θ → 0 ≤ δ → δ ≤ ρ → δ + β / Real.sqrt θ ≤ ε →
      (1 / 2 : ℝ) * max (Real.sqrt (∑ i, min 0 (τ i) ^ 2)) ((Real.log 2 * ∑ i, α i) / θ) < ρ →
      Metric.truncEdistExcess ρ
        (approxSolSet (compositeOptMap X (fun z ↦ (smoothGoalOuter α τ θ z : EReal)) F) δ)
        (approxSolSet (compositeOptMap X (fun z ↦ (goalOuter α τ z : EReal)) F) ε) ≤
      ENNReal.ofReal (β / Real.sqrt θ) := by
  obtain ⟨αc, hαc0, _, _, hstab⟩ :=
    exists_subdiff_excess_stability_coe_le_ofReal_sqrt (inGamma0_goalOuter hα) (2 * ρ)
  let αBar : ℝ := Real.log 2 * ∑ i, α i
  refine ⟨αc * Real.sqrt αBar, mul_nonneg hαc0 (Real.sqrt_nonneg _), fun hθ hδ0 hδρ hε hρ ↦ ?_⟩
  have hsub := hstab (inGamma0_smoothGoalOuter (τ := τ) hα hθ)
    (goalOuter_epigraph_origin_dist_lt hα hθ hρ)
    (fun z _ ↦ abs_smoothGoalOuter_sub_goalOuter_le hα hθ z)
  rw [Real.sqrt_div (mul_nonneg (Real.log_nonneg one_le_two) (Finset.sum_nonneg fun i _ ↦ hα i)),
    ← mul_div_assoc] at hsub
  exact composite_sol_excess_le_of_subdiff_excess hp hδ0 hδρ
    (div_nonneg (mul_nonneg hαc0 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) hε hsub
/-! ### Distributionally Robust Optimization Rate -/
/-- Worst-case linear expectation `h(z) = sup_{p ∈ A} ⟪p, z⟫` over an ambiguity set `A`. -/
def droOuter (A : Set (EuclideanSpace ℝ (Fin m))) (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  sSup ((fun p ↦ ⟪p, z⟫_ℝ) '' A)
/-- Definitional unfolding of `droOuter`. -/
theorem droOuter_def (A : Set (EuclideanSpace ℝ (Fin m))) (z : EuclideanSpace ℝ (Fin m)) :
  droOuter A z = sSup ((fun p ↦ ⟪p, z⟫_ℝ) '' A) := rfl
/-- Compact attainment of `droOuter A z` for any nonempty closed `A ⊆ Optimization.stdSimplex`. -/
theorem exists_mem_droOuter_eq {A : Set (EuclideanSpace ℝ (Fin m))}
    (hA_ne : A.Nonempty) (hA_cl : IsClosed A) (hA_sub : A ⊆ Optimization.stdSimplex (Fin m))
    (z : EuclideanSpace ℝ (Fin m)) :
    ∃ pStar ∈ A, droOuter A z = ⟪pStar, z⟫_ℝ ∧ ∀ p ∈ A, ⟪p, z⟫_ℝ ≤ droOuter A z := by
  have himg := (Optimization.isCompact_stdSimplex.of_isClosed_subset hA_cl hA_sub).image
    (continuous_id.inner continuous_const : Continuous fun p : EuclideanSpace ℝ (Fin m) ↦ ⟪p, z⟫_ℝ)
  obtain ⟨pStar, hpA, hp_eq⟩ := himg.sSup_mem (hA_ne.image _)
  exact ⟨pStar, hpA, hp_eq.symm, fun p hp ↦ le_csSup himg.bddAbove ⟨p, hp, rfl⟩⟩
private lemma norm_le_one_of_mem_stdSimplex {p : EuclideanSpace ℝ (Fin m)}
    (hp : p ∈ Optimization.stdSimplex (Fin m)) : ‖p‖ ≤ 1 := by
  obtain ⟨hnn, hsum⟩ := Optimization.mem_stdSimplex_iff.1 hp
  have hsq : ‖p‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine (Finset.sum_le_sum (g := fun i ↦ p i * 1) fun i _ ↦ ?_).trans_eq (by simp [hsum])
    rw [Real.norm_of_nonneg (hnn i), sq]; exact mul_le_mul_of_nonneg_left
      ((Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)).trans_eq hsum) (hnn i)
  nlinarith [norm_nonneg p]
/-- For a nonempty closed `A ⊆ Optimization.stdSimplex (Fin m)`, `droOuter A` lies in `InGamma0`. -/
theorem inGamma0_droOuter {A : Set (EuclideanSpace ℝ (Fin m))}
    (hA_ne : A.Nonempty) (hA_cl : IsClosed A) (hA_sub : A ⊆ Optimization.stdSimplex (Fin m)) :
    InGamma0 (fun z ↦ (droOuter A z : EReal)) := by
  have hbd : ∀ u v, droOuter A u - droOuter A v ≤ ‖u - v‖ := fun u v ↦ by
    obtain ⟨p, hp, heq, _⟩ := exists_mem_droOuter_eq hA_ne hA_cl hA_sub u
    obtain ⟨_, _, _, hle⟩ := exists_mem_droOuter_eq hA_ne hA_cl hA_sub v
    have hin : ⟪p, u⟫_ℝ - ⟪p, v⟫_ℝ ≤ ‖p‖ * ‖u - v‖ := by
      rw [← inner_sub_right]; exact real_inner_le_norm p (u - v)
    linarith [hle p hp, mul_le_mul_of_nonneg_right (norm_le_one_of_mem_stdSimplex (hA_sub hp))
      (norm_nonneg (u - v))]
  refine inGamma0_coe_of_continuous_convexOn ((LipschitzWith.of_dist_le_mul (K := 1) fun z₁ z₂ ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_le]
    exact ⟨by linarith [hbd z₂ z₁, norm_sub_rev z₁ z₂], hbd z₁ z₂⟩).continuous) ⟨convex_univ, ?_⟩
  intro z₁ _ z₂ _ a b ha hb _; obtain ⟨_, _, _, h₁⟩ := exists_mem_droOuter_eq hA_ne hA_cl hA_sub z₁
  obtain ⟨pStar, hpStar, heq, _⟩ := exists_mem_droOuter_eq hA_ne hA_cl hA_sub (a • z₁ + b • z₂)
  obtain ⟨_, _, _, hle₂⟩ := exists_mem_droOuter_eq hA_ne hA_cl hA_sub z₂
  rw [heq, inner_add_right, inner_smul_right, inner_smul_right]
  exact add_le_add (mul_le_mul_of_nonneg_left (h₁ pStar hpStar) ha)
    (mul_le_mul_of_nonneg_left (hle₂ pStar hpStar) hb)
/-- Pointwise bound on `|droOuter Aν z - droOuter A z|` over `Metric.closedBall 0 ρBar`. -/
theorem abs_droOuter_sub_droOuter_le {A Aν : Set (EuclideanSpace ℝ (Fin m))} {ρBar : ℝ}
    (hA_ne : A.Nonempty) (hA_cl : IsClosed A) (hA_sub : A ⊆ Optimization.stdSimplex (Fin m))
    (hAν_ne : Aν.Nonempty) (hAν_cl : IsClosed Aν) (hAν_sub : Aν ⊆ Optimization.stdSimplex (Fin m))
    (hρBar : 0 ≤ ρBar) {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ Metric.closedBall 0 ρBar) :
    |droOuter Aν z - droOuter A z| ≤
      ρBar * (max (Metric.edistExcess A Aν) (Metric.edistExcess Aν A)).toReal := by
  let S := Optimization.stdSimplex (Fin m)
  have hfin : max (Metric.edistExcess A Aν) (Metric.edistExcess Aν A) < ⊤ := by
    rw [← Metric.hausdorffEDist_eq_max_edistExcess, lt_top_iff_ne_top]
    exact Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hA_ne hAν_ne
      (Optimization.isCompact_stdSimplex.of_isClosed_subset hA_cl hA_sub).isBounded
      (Optimization.isCompact_stdSimplex.of_isClosed_subset hAν_cl hAν_sub).isBounded
  have hz_norm : ‖z‖ ≤ ρBar := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hone : ∀ {B C}, B.Nonempty → IsClosed B → B ⊆ S → C.Nonempty → IsClosed C → C ⊆ S →
      Metric.edistExcess B C < ⊤ → droOuter B z - droOuter C z ≤
        ρBar * (Metric.edistExcess B C).toReal := fun hBn hBc hBs hCn hCc hCs hBC ↦ by
    obtain ⟨pB, hpB, heqB, _⟩ := exists_mem_droOuter_eq hBn hBc hBs z
    obtain ⟨_, _, _, hleC⟩ := exists_mem_droOuter_eq hCn hCc hCs z
    obtain ⟨pC, hpC, hp_dist⟩ := Metric.exists_dist_le_toReal_edistExcess hCc hpB hBC
    have hin : ⟪pB, z⟫_ℝ - ⟪pC, z⟫_ℝ ≤ ‖pB - pC‖ * ‖z‖ := by
      rw [← inner_sub_left]; exact real_inner_le_norm (pB - pC) z
    linarith [hleC pC hpC, mul_le_mul (dist_eq_norm pB pC ▸ hp_dist) hz_norm (norm_nonneg _)
      ENNReal.toReal_nonneg]
  have h1 := hone hAν_ne hAν_cl hAν_sub hA_ne hA_cl hA_sub ((le_max_right _ _).trans_lt hfin)
  have h2 := hone hA_ne hA_cl hA_sub hAν_ne hAν_cl hAν_sub ((le_max_left _ _).trans_lt hfin)
  have hm1 := ENNReal.toReal_mono hfin.ne (le_max_right (Metric.edistExcess A Aν) _)
  have hm2 := ENNReal.toReal_mono hfin.ne (le_max_left _ (Metric.edistExcess Aν A))
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
/-- Quantitative `O(√α)` approximate-solution excess bound over `Optimization.stdSimplex`. -/
theorem exists_dro_approxSolSet_excess_le {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {A : Set (EuclideanSpace ℝ (Fin m))}
    (hA_ne : A.Nonempty) (hA_cl : IsClosed A) (hA_sub : A ⊆ Optimization.stdSimplex (Fin m))
    (hp : IsCompositeProblem X (fun z ↦ (droOuter A z : EReal)) F) (ρ : ℝ) :
    ∃ β ≥ (0 : ℝ), ∀ {Aν : Set (EuclideanSpace ℝ (Fin m))} {δ ε : ℝ},
      Aν.Nonempty → IsClosed Aν → Aν ⊆ Optimization.stdSimplex (Fin m) → 0 ≤ δ → δ ≤ ρ →
      δ + β * Real.sqrt (max (Metric.edistExcess A Aν) (Metric.edistExcess Aν A)).toReal ≤ ε →
      Metric.truncEdistExcess ρ
        (approxSolSet (compositeOptMap X (fun z ↦ (droOuter Aν z : EReal)) F) δ)
        (approxSolSet (compositeOptMap X (fun z ↦ (droOuter A z : EReal)) F) ε) ≤
      ENNReal.ofReal
        (β * Real.sqrt (max (Metric.edistExcess A Aν) (Metric.edistExcess Aν A)).toReal) := by
  by_cases hρ0 : 0 < ρ
  · obtain ⟨αc, hαc0, ρBar, hρBar0, hstab⟩ := exists_subdiff_excess_stability_coe_le_ofReal_sqrt
      (inGamma0_droOuter hA_ne hA_cl hA_sub) (2 * ρ)
    refine ⟨αc * Real.sqrt ρBar, mul_nonneg hαc0 (Real.sqrt_nonneg _),
      fun hAν_ne hAν_cl hAν_sub hδ0 hδρ hε ↦ ?_⟩
    have hd0 : ∀ {B}, B.Nonempty → IsClosed B → B ⊆ Optimization.stdSimplex (Fin m) →
        Metric.infDist 0 (epigraph (fun z ↦ (droOuter B z : EReal))) = 0 := fun hBn hBc hBs ↦
      let ⟨_, _, heq₀, _⟩ := exists_mem_droOuter_eq hBn hBc hBs 0
      Metric.infDist_zero_of_mem (mem_epigraph_iff.2 (by
        change (droOuter _ 0 : EReal) ≤ (0 : ℝ); rw [heq₀, inner_zero_right]))
    have hsub := hstab (inGamma0_droOuter hAν_ne hAν_cl hAν_sub)
      (by rw [hd0 hAν_ne hAν_cl hAν_sub, hd0 hA_ne hA_cl hA_sub, max_self]; linarith)
      (fun z hz ↦ abs_droOuter_sub_droOuter_le hA_ne hA_cl hA_sub hAν_ne hAν_cl hAν_sub hρBar0 hz)
    rw [Real.sqrt_mul hρBar0, ← mul_assoc] at hsub
    exact composite_sol_excess_le_of_subdiff_excess hp hδ0 hδρ
      (mul_nonneg (mul_nonneg hαc0 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) hε hsub
  · refine ⟨0, le_rfl, fun {Aν δ ε} hAν_ne hAν_cl hAν_sub hδ0 hδρ hε ↦ ?_⟩; rw [zero_mul] at hε ⊢
    refine composite_sol_excess_le_of_subdiff_excess hp hδ0 hδρ le_rfl hε ?_
    rw [Metric.truncEdistExcess_le_iff]; rintro ⟨zν, vν⟩ hmem hdist; exfalso
    have hn : max ‖zν‖ ‖vν‖ ≤ 2 * ρ := by simpa [dist_zero_right, Prod.norm_def] using hdist
    have hv0 : vν = 0 := norm_le_zero_iff.1 (by linarith [le_max_right ‖zν‖ ‖vν‖, not_lt.1 hρ0])
    let ones : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    obtain ⟨pStar, hpStar, heqStar, _⟩ := exists_mem_droOuter_eq hAν_ne hAν_cl hAν_sub (zν - ones)
    obtain ⟨_, _, _, hle_zν⟩ := exists_mem_droOuter_eq hAν_ne hAν_cl hAν_sub zν
    have hp_ones : ⟪pStar, ones⟫_ℝ = 1 := by
      rw [PiLp.inner_apply]; simp [(Optimization.mem_stdSimplex_iff.1 (hAν_sub hpStar)).2, ones]
    have hineq := (mem_innerLimitingSubdiff_iff_of_inGamma0
      (inGamma0_droOuter hAν_ne hAν_cl hAν_sub)).1 hmem |>.2 (zν - ones)
    dsimp only at hineq; rw [hv0, inner_zero_left, EReal.coe_zero, add_zero, EReal.coe_le_coe_iff,
      heqStar, inner_sub_right, hp_ones] at hineq; linarith [hle_zν pStar hpStar]
/-! ### Augmented Lagrangian Method Rate -/
/-- Equality-constraint subspace `{z ∈ ℝ^m | ∀ i ≠ 0, z_i = 0}` for `1 ≤ m`. -/
def augLagFeasibleSubspace (hm : 1 ≤ m) : Set (EuclideanSpace ℝ (Fin m)) :=
  {z | ∀ i : Fin m, i ≠ ⟨0, hm⟩ → z.ofLp i = 0}
/-- Definitional unfolding of `augLagFeasibleSubspace`. -/
theorem augLagFeasibleSubspace_def (hm : 1 ≤ m) :
    augLagFeasibleSubspace hm = {z | ∀ i : Fin m, i ≠ ⟨0, hm⟩ → z.ofLp i = 0} := rfl
/-- Exact equality-constrained outer potential `h(z) = z_0 + δ_{ℝ × {0}^{m-1}}(z)`. -/
def augLagTargetOuter (hm : 1 ≤ m) (z : EuclideanSpace ℝ (Fin m)) : EReal :=
  (z.ofLp ⟨0, hm⟩ : EReal) + charIndicator (augLagFeasibleSubspace hm) z
/-- Definitional unfolding of `augLagTargetOuter`. -/
theorem augLagTargetOuter_def (hm : 1 ≤ m) (z : EuclideanSpace ℝ (Fin m)) : augLagTargetOuter hm z =
    (z.ofLp ⟨0, hm⟩ : EReal) + charIndicator (augLagFeasibleSubspace hm) z := rfl
/-- Augmented Lagrangian outer potential `h^ν(z) = z_0 + ∑_{i ≠ 0} (y_i z_i + (1/2) θ z_i^2)`. -/
def augLagApproxOuter (hm : 1 ≤ m) (yν : EuclideanSpace ℝ (Fin m)) (θ : ℝ)
    (z : EuclideanSpace ℝ (Fin m)) : ℝ := z.ofLp ⟨0, hm⟩ +
  ∑ i ∈ Finset.univ.erase ⟨0, hm⟩, (yν.ofLp i * z.ofLp i + (1 / 2 : ℝ) * θ * z.ofLp i ^ 2)
/-- Definitional unfolding of `augLagApproxOuter`. -/
theorem augLagApproxOuter_def (hm : 1 ≤ m) (yν : EuclideanSpace ℝ (Fin m)) (θ : ℝ)
    (z : EuclideanSpace ℝ (Fin m)) : augLagApproxOuter hm yν θ z = z.ofLp ⟨0, hm⟩ +
  ∑ i ∈ Finset.univ.erase ⟨0, hm⟩, (yν.ofLp i * z.ofLp i + (1 / 2 : ℝ) * θ * z.ofLp i ^ 2) := rfl
/-- Tail `ℓ_∞` multiplier norm `max_{i ≠ 0} |y_i|` on coordinates `{1, …, m - 1}`. -/
def tailInfNorm (hm : 1 ≤ m) (yν : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ((Finset.univ.erase (⟨0, hm⟩ : Fin m)).sup (fun i ↦ ‖yν.ofLp i‖₊) : ℝ≥0)
/-- Definitional unfolding of `tailInfNorm`. -/
theorem tailInfNorm_def (hm : 1 ≤ m) (yν : EuclideanSpace ℝ (Fin m)) : tailInfNorm hm yν =
    ((Finset.univ.erase (⟨0, hm⟩ : Fin m)).sup (fun i ↦ ‖yν.ofLp i‖₊) : ℝ≥0) := rfl
/-- `augLagTargetOuter hm` belongs to `InGamma0`. -/
theorem inGamma0_augLagTargetOuter (hm : 1 ≤ m) : InGamma0 (augLagTargetOuter hm) := by
  have hlin := inGamma0_coe_of_continuous_convexOn (continuous_coord (⟨0, hm⟩ : Fin m))
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [smul_eq_mul]⟩
  have hsub : InGamma0 (charIndicator (augLagFeasibleSubspace hm)) := by
    rw [inGamma0_charIndicator_iff]
    refine ⟨⟨0, fun _ _ ↦ rfl⟩, ?_, fun z₁ hz₁ z₂ hz₂ _ _ _ _ _ i hi ↦ by simp [hz₁ i hi, hz₂ i hi]⟩
    rw [show augLagFeasibleSubspace hm = ⋂ i ∈ Finset.univ.erase ⟨0, hm⟩, {z | z.ofLp i = 0} by
      ext z; simp [augLagFeasibleSubspace]]
    exact isClosed_biInter fun i _ ↦ isClosed_eq (continuous_coord i) continuous_const
  have h0 : charIndicator (augLagFeasibleSubspace hm) 0 = 0 := charIndicator_of_mem fun _ _ ↦ rfl
  exact hlin.add_of_exists_ne_top hsub ⟨0, EReal.coe_ne_top _, h0 ▸ EReal.zero_ne_top⟩
/-- For `θ ≥ 0`, `augLagApproxOuter hm yν θ` coerces to a functional in `InGamma0`. -/
theorem inGamma0_augLagApproxOuter (hm : 1 ≤ m) (yν : EuclideanSpace ℝ (Fin m)) {θ : ℝ}
    (hθ : 0 ≤ θ) : InGamma0 (fun z ↦ (augLagApproxOuter hm yν θ z : EReal)) := by
  refine inGamma0_coe_of_continuous_convexOn ((continuous_coord ⟨0, hm⟩).add <|
    continuous_sum _ fun i _ ↦ (continuous_const.mul (continuous_coord i)).add
      (continuous_const.mul ((continuous_coord i).pow 2)))
    (ConvexOn.add ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [smul_eq_mul]⟩ <|
      convexOn_sum _ fun i _ ↦ ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb _ ↦ ?_⟩)
  have hsq : (a * z₁.ofLp i + b * z₂.ofLp i) ^ 2 ≤ a * z₁.ofLp i ^ 2 + b * z₂.ofLp i ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (z₁.ofLp i - z₂.ofLp i))]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
private lemma subdiff_sepTail_coord {hm : 1 ≤ m} {ψ : Fin m → ℝ → ℝ}
    {z v : EuclideanSpace ℝ (Fin m)} (hsub : ∀ z',
      ((z.ofLp ⟨0, hm⟩ + ∑ j ∈ Finset.univ.erase ⟨0, hm⟩, ψ j (z.ofLp j) : ℝ) : EReal) +
        (⟪v, z' - z⟫_ℝ : EReal) ≤
      ((z'.ofLp ⟨0, hm⟩ + ∑ j ∈ Finset.univ.erase ⟨0, hm⟩, ψ j (z'.ofLp j) : ℝ) : EReal)) :
    v.ofLp ⟨0, hm⟩ = 1 ∧ ∀ i ∈ Finset.univ.erase ⟨0, hm⟩, ∀ t : ℝ,
      t * v.ofLp i ≤ ψ i (z.ofLp i + t) - ψ i (z.ofLp i) := by
  let i0 : Fin m := ⟨0, hm⟩; refine ⟨?_, fun i hi_er t ↦ ?_⟩
  · have hstep : ∀ t : ℝ, t * v.ofLp i0 ≤ t := fun t ↦ by
      have hi := hsub (z + t • EuclideanSpace.single i0 1)
      rw [add_sub_cancel_left, inner_smul_single_right, ← EReal.coe_add, EReal.coe_le_coe_iff] at hi
      have hs : ∑ j ∈ Finset.univ.erase i0, ψ j ((z + t • EuclideanSpace.single i0 1).ofLp j) =
          ∑ j ∈ Finset.univ.erase i0, ψ j (z.ofLp j) :=
        Finset.sum_congr rfl fun j hj ↦ by simp [i0, (Finset.mem_erase.1 hj).1]
      rw [hs] at hi; simp only [i0, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte,
        smul_eq_mul, mul_one] at hi; linarith
    linarith [hstep 1, hstep (-1)]
  · let z' : EuclideanSpace ℝ (Fin m) := z + t • EuclideanSpace.single i 1
    have hi := hsub z'; dsimp only [z'] at hi
    rw [add_sub_cancel_left, inner_smul_single_right, ← EReal.coe_add, EReal.coe_le_coe_iff] at hi
    have h0 : z'.ofLp i0 = z.ofLp i0 := by simp [z', i0, (Finset.mem_erase.1 hi_er).1.symm]
    have hdiff : (∑ j ∈ Finset.univ.erase i0, ψ j (z'.ofLp j)) -
        ∑ j ∈ Finset.univ.erase i0, ψ j (z.ofLp j) = ψ i (z.ofLp i + t) - ψ i (z.ofLp i) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i
        (fun k _ hki ↦ by simp [z', hki]) (fun hnot ↦ absurd hi_er hnot)]; simp [z']
    change (z.ofLp i0 + ∑ j ∈ Finset.univ.erase i0, ψ j (z.ofLp j)) + t * v.ofLp i ≤
      z'.ofLp i0 + ∑ j ∈ Finset.univ.erase i0, ψ j (z'.ofLp j) at hi; linarith
private lemma mem_subdiff_augLagTargetOuter_of_feasible {hm : 1 ≤ m}
    {z v : EuclideanSpace ℝ (Fin m)} (hz : z ∈ augLagFeasibleSubspace hm)
    (hv0 : v.ofLp ⟨0, hm⟩ = 1) : v ∈ innerLimitingSubdiff (augLagTargetOuter hm) z := by
  rw [mem_innerLimitingSubdiff_iff_of_inGamma0 (inGamma0_augLagTargetOuter hm)]
  have hval : augLagTargetOuter hm z = (z.ofLp ⟨0, hm⟩ : EReal) := by
    simp [augLagTargetOuter_def, charIndicator_of_mem hz]
  refine ⟨hval ▸ EReal.coe_ne_top _, fun z' ↦ ?_⟩; by_cases hz' : z' ∈ augLagFeasibleSubspace hm
  · rw [hval, augLagTargetOuter_def, charIndicator_of_mem hz', add_zero, ← EReal.coe_add,
      EReal.coe_le_coe_iff, PiLp.inner_apply, Finset.sum_eq_single ⟨0, hm⟩
        (fun i _ hi ↦ by simp [hz' i hi, hz i hi]) fun h ↦ absurd (Finset.mem_univ _) h]
    simp [hv0]
  · simp [augLagTargetOuter_def, charIndicator_of_notMem hz']
/-- Subgradient graph excess bound for `augLagApproxOuter` when `0 < θ` and `0 ≤ ρ`. -/
theorem augLag_subdiff_excess_le (hm : 1 ≤ m) (yν : EuclideanSpace ℝ (Fin m)) {θ ρ : ℝ}
    (hθ : 0 < θ) (hρ : 0 ≤ ρ) :
    Metric.truncEdistExcess (2 * ρ)
      (setValuedGraph (innerLimitingSubdiff (fun z ↦ (augLagApproxOuter hm yν θ z : EReal))))
      (setValuedGraph (innerLimitingSubdiff (augLagTargetOuter hm))) ≤
    ENNReal.ofReal (((2 * ρ + tailInfNorm hm yν) * Real.sqrt ((m - 1 : ℕ) : ℝ)) / θ) := by
  rw [Metric.truncEdistExcess_le_iff]; rintro ⟨zν, vν⟩ hmem hdist
  have hsub :=
    (mem_innerLimitingSubdiff_iff_of_inGamma0 (inGamma0_augLagApproxOuter hm yν hθ.le)).1 hmem |>.2
  dsimp only at hsub; let i0 : Fin m := ⟨0, hm⟩
  have hvn : ‖vν‖ ≤ 2 * ρ :=
    (le_max_right ‖zν‖ ‖vν‖).trans (by simpa [dist_zero_right, Prod.norm_def] using hdist)
  obtain ⟨hv0, hcoord⟩ := subdiff_sepTail_coord (hm := hm)
    (ψ := fun j s ↦ yν.ofLp j * s + (1 / 2 : ℝ) * θ * s ^ 2) hsub
  have hvi : ∀ i ∈ Finset.univ.erase i0, vν.ofLp i = yν.ofLp i + θ * zν.ofLp i := fun i hi_er ↦ by
    set d : ℝ := vν.ofLp i - (yν.ofLp i + θ * zν.ofLp i); let t : ℝ := d / θ
    have hstep := hcoord i hi_er t
    have hdt : t * d ≤ (1 / 2 : ℝ) * θ * t ^ 2 := by
      linarith [show yν.ofLp i * (zν.ofLp i + t) + (1 / 2 : ℝ) * θ * (zν.ofLp i + t) ^ 2 -
        (yν.ofLp i * zν.ofLp i + (1 / 2 : ℝ) * θ * zν.ofLp i ^ 2) =
        (yν.ofLp i + θ * zν.ofLp i) * t + (1 / 2 : ℝ) * θ * t ^ 2 by ring]
    have hmul := mul_le_mul_of_nonneg_left hdt hθ.le
    have h1 : θ * (t * d) = d ^ 2 := by dsimp [t]; field_simp [hθ.ne']
    have h2 : θ * ((1 / 2 : ℝ) * θ * t ^ 2) = d ^ 2 / 2 := by dsimp [t]; field_simp [hθ.ne']
    have hd0 : d = 0 := (by nlinarith); linarith
  let zBar : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i0 (zν.ofLp i0)
  have hBar_mem : (zBar, vν) ∈ setValuedGraph (innerLimitingSubdiff (augLagTargetOuter hm)) :=
    mem_subdiff_augLagTargetOuter_of_feasible (fun i hi ↦ by simp [zBar, i0, hi]) hv0
  refine (Metric.infEDist_le_edist_of_mem hBar_mem).trans ?_
  rw [Prod.edist_eq, edist_self, max_eq_left zero_le, edist_dist, dist_eq_norm]
  refine ENNReal.ofReal_le_ofReal ?_; set c : ℝ := (2 * ρ + tailInfNorm hm yν) / θ
  have hc_nn : 0 ≤ c := div_nonneg (add_nonneg (by linarith) (NNReal.coe_nonneg _)) hθ.le
  have hsq : ‖zν - zBar‖ ^ 2 ≤ ((m - 1 : ℕ) : ℝ) * c ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, sum_univ_eq_add_erase i0,
      show ‖(zν - zBar).ofLp i0‖ ^ 2 = 0 by simp [zBar], zero_add]
    refine (Finset.sum_le_sum (g := fun _ ↦ c ^ 2) fun i hi_er ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_fin,
        nsmul_eq_mul])
    have hvi_le : |vν.ofLp i| ≤ 2 * ρ := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vν i).trans hvn
    have hyi_le : |yν.ofLp i| ≤ tailInfNorm hm yν := by
      rw [← Real.norm_eq_abs, ← coe_nnNorm, tailInfNorm_def]
      exact NNReal.coe_le_coe.2 (Finset.le_sup (f := fun j ↦ ‖yν.ofLp j‖₊) hi_er)
    have hθz : θ * |zν.ofLp i| ≤ 2 * ρ + tailInfNorm hm yν := by
      rw [← abs_of_pos hθ, ← abs_mul,
        show θ * zν.ofLp i = vν.ofLp i - yν.ofLp i by linarith [hvi i hi_er]]
      exact (abs_sub _ _).trans (add_le_add hvi_le hyi_le)
    rw [show (zν - zBar).ofLp i = zν.ofLp i by simp [zBar, (Finset.mem_erase.1 hi_er).1],
      Real.norm_eq_abs]
    exact sq_le_sq.2 (by rw [abs_abs, abs_of_nonneg hc_nn, le_div_iff₀ hθ]; linarith)
  rw [show ((2 * ρ + tailInfNorm hm yν) * Real.sqrt ((m - 1 : ℕ) : ℝ)) / θ =
    Real.sqrt ((m - 1 : ℕ) : ℝ) * c by dsimp [c]; ring]
  have hsq2 : (Real.sqrt ((m - 1 : ℕ) : ℝ) * c) ^ 2 = ((m - 1 : ℕ) : ℝ) * c ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  nlinarith [norm_nonneg (zν - zBar), mul_nonneg (Real.sqrt_nonneg ((m - 1 : ℕ) : ℝ)) hc_nn]
/-- Quantitative approximate-solution excess bound for augmented Lagrangian approximations. -/
theorem augLag_approxSolSet_excess_le
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hm : 1 ≤ m) (yν : EuclideanSpace ℝ (Fin m)) {θ δ ε ρ : ℝ}
    (hp : IsCompositeProblem X (augLagTargetOuter hm) F) (hθ : 0 < θ) (hδ0 : 0 ≤ δ) (hδρ : δ ≤ ρ)
    (hε : δ + ((2 * ρ + tailInfNorm hm yν) * Real.sqrt ((m - 1 : ℕ) : ℝ)) / θ ≤ ε) :
    Metric.truncEdistExcess ρ
      (approxSolSet (compositeOptMap X (fun z ↦ (augLagApproxOuter hm yν θ z : EReal)) F) δ)
      (approxSolSet (compositeOptMap X (augLagTargetOuter hm) F) ε) ≤
    ENNReal.ofReal (((2 * ρ + tailInfNorm hm yν) * Real.sqrt ((m - 1 : ℕ) : ℝ)) / θ) :=
  composite_sol_excess_le_of_subdiff_excess hp hδ0 hδρ
    (div_nonneg (mul_nonneg (add_nonneg (by linarith [hδ0.trans hδρ]) (NNReal.coe_nonneg _))
      (Real.sqrt_nonneg _)) hθ.le) hε (augLag_subdiff_excess_le hm yν hθ (hδ0.trans hδρ))
/-! ### Exact `L₁` Penalty Consistency and Exactness -/
/-- Exact `L₁` penalty outer potential `h^ν(z) = z_0 + ∑_{i ≠ 0} θ |z_i|` on `ℝ^m`. -/
def exactPenOuter (hm : 1 ≤ m) (θ : ℝ) (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  z.ofLp ⟨0, hm⟩ + ∑ i ∈ Finset.univ.erase ⟨0, hm⟩, θ * |z.ofLp i|
/-- Definitional unfolding of `exactPenOuter`. -/
theorem exactPenOuter_def (hm : 1 ≤ m) (θ : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    exactPenOuter hm θ z = z.ofLp ⟨0, hm⟩ + ∑ i ∈ Finset.univ.erase ⟨0, hm⟩, θ * |z.ofLp i| := rfl
private lemma exactPenOuter_eq_of_feasible {hm : 1 ≤ m} {z : EuclideanSpace ℝ (Fin m)}
    (hz : z ∈ augLagFeasibleSubspace hm) (θ : ℝ) :
    (exactPenOuter hm θ z : EReal) = augLagTargetOuter hm z := by
  rw [augLagTargetOuter_def, charIndicator_of_mem hz, add_zero, exactPenOuter_def,
    Finset.sum_eq_zero fun i hi ↦ by simp [hz i (Finset.mem_erase.1 hi).1], add_zero]
/-- For `θ ≥ 0`, `exactPenOuter hm θ` coerces to a functional in `InGamma0`. -/
theorem inGamma0_exactPenOuter (hm : 1 ≤ m) {θ : ℝ} (hθ : 0 ≤ θ) :
    InGamma0 (fun z ↦ (exactPenOuter hm θ z : EReal)) := by
  refine inGamma0_coe_of_continuous_convexOn ((continuous_coord ⟨0, hm⟩).add <|
    continuous_sum _ fun i _ ↦ continuous_const.mul (continuous_coord i).abs) ?_
  refine ConvexOn.add ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [smul_eq_mul]⟩
    (convexOn_sum _ fun i _ ↦ ConvexOn.smul hθ ⟨convex_univ, fun _ _ _ _ a b ha hb _ ↦ ?_⟩)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
/-- As `θSeq → ∞`, `exactPenOuter hm (θSeq ν)` Γ-converges to `augLagTargetOuter hm`. -/
theorem tendstoGamma_exactPenOuter (hm : 1 ≤ m) {θSeq : ℕ → ℝ}
    (hθ_nn : ∀ ν, 0 ≤ θSeq ν) (hθ_lim : Tendsto θSeq atTop atTop) :
    TauCeti.TendstoGamma (fun ν z ↦ (exactPenOuter hm (θSeq ν) z : EReal))
      (augLagTargetOuter hm) where
  le_liminf z zSeq hz := by
    by_cases hz_feas : z ∈ augLagFeasibleSubspace hm
    · rw [augLagTargetOuter_def, charIndicator_of_mem hz_feas, add_zero]
      have hz0 : Tendsto (fun ν ↦ (((zSeq ν).ofLp ⟨0, hm⟩ : ℝ) : EReal)) atTop
          (𝓝 ((z.ofLp ⟨0, hm⟩ : EReal))) :=
        EReal.tendsto_coe.2 ((((continuous_coord ⟨0, hm⟩).tendsto z).comp hz).congr fun _ ↦ rfl)
      exact hz0.liminf_eq.symm.trans_le (liminf_le_liminf (Eventually.of_forall fun ν ↦
        EReal.coe_le_coe_iff.2 (le_add_of_nonneg_right
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hθ_nn ν) (abs_nonneg _)))))
    · obtain ⟨iStar, hiStar, hne0⟩ : ∃ i ∈ Finset.univ.erase ⟨0, hm⟩, z.ofLp i ≠ 0 := by
        by_contra! h; exact hz_feas fun i hi ↦ h i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
      have hz_i := ((continuous_coord iStar).abs.tendsto z).comp hz
      have hz_0 := ((continuous_coord ⟨0, hm⟩).tendsto z).comp hz
      have h_atTop : Tendsto (fun ν ↦ exactPenOuter hm (θSeq ν) (zSeq ν)) atTop atTop := by
        rw [tendsto_atTop_atTop]; intro M
        obtain ⟨N, hN⟩ := eventually_atTop.1
          ((hz_i.eventually (Ici_mem_nhds (half_lt_self (abs_pos.2 hne0)))).and
            ((hz_0.eventually (Ici_mem_nhds (sub_one_lt (z.ofLp ⟨0, hm⟩)))).and
              (hθ_lim.eventually_ge_atTop ((M - (z.ofLp ⟨0, hm⟩ - 1)) / (|z.ofLp iStar| / 2)))))
        refine ⟨N, fun ν hν ↦ ?_⟩; obtain ⟨hi_ge, h0_ge, hθ_ge⟩ := hN ν hν
        dsimp only [Function.comp_apply, mem_Ici] at hi_ge h0_ge
        have hsingle := Finset.single_le_sum
          (fun i _ ↦ mul_nonneg (hθ_nn ν) (abs_nonneg ((zSeq ν).ofLp i))) hiStar
        have hprod : M - (z.ofLp ⟨0, hm⟩ - 1) ≤ θSeq ν * |(zSeq ν).ofLp iStar| :=
          ((div_le_iff₀ (half_pos (abs_pos.2 hne0))).1 hθ_ge).trans
            (mul_le_mul_of_nonneg_left hi_ge (hθ_nn ν))
        dsimp only [exactPenOuter_def]; linarith
      exact le_top.trans_eq (EReal.tendsto_coe_atTop.comp h_atTop).liminf_eq.symm
  exists_tendsto_limsup_le z := ⟨fun _ ↦ z, tendsto_const_nhds, by
    by_cases hz_feas : z ∈ augLagFeasibleSubspace hm
    · simp_rw [exactPenOuter_eq_of_feasible hz_feas]; rw [limsup_const]
    · simp [augLagTargetOuter_def, charIndicator_of_notMem hz_feas]⟩
/-- Full consistency (`IsConsistentApprox`) of exact `L₁` penalty approximations as `θSeq → ∞`. -/
theorem exactPen_isConsistentApprox
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hm : 1 ≤ m) {θSeq : ℕ → ℝ} (hθ_nn : ∀ ν, 0 ≤ θSeq ν) (hθ_lim : Tendsto θSeq atTop atTop)
    (hp : IsCompositeProblem X (augLagTargetOuter hm) F) :
    IsConsistentApprox
      (fun ν ↦ compositeObj X (fun z ↦ (exactPenOuter hm (θSeq ν) z : EReal)) F)
      (fun ν ↦ compositeOptMap X (fun z ↦ (exactPenOuter hm (θSeq ν) z : EReal)) F)
      (compositeObj X (augLagTargetOuter hm) F) (compositeOptMap X (augLagTargetOuter hm) F) := by
  have hGamma_h := tendstoGamma_exactPenOuter hm hθ_nn hθ_lim
  refine ⟨⟨fun x xSeq hx ↦ ?_, fun x ↦ ⟨fun _ ↦ x, tendsto_const_nhds, ?_⟩⟩, ?_⟩
  · by_cases hxX : x ∈ X
    · rw [compositeObj_of_mem hxX]
      exact (hGamma_h.le_liminf ((hp.locallyLipschitz.continuous.tendsto x).comp hx)).trans
        (liminf_le_liminf (Eventually.of_forall fun ν ↦
          le_add_of_nonneg_left (charIndicator_nonneg X (xSeq ν))))
    · rw [liminf_congr ((hx.eventually (hp.isClosed.isOpen_compl.mem_nhds hxX)).mono fun _ hν ↦
        compositeObj_of_notMem_of_ne_bot hν (EReal.coe_ne_bot _)), liminf_const]; exact le_top
  · by_cases hxX : x ∈ X
    · by_cases hz_feas : F x ∈ augLagFeasibleSubspace hm
      · simp_rw [compositeObj_of_mem hxX, exactPenOuter_eq_of_feasible hz_feas]; rw [limsup_const]
      · rw [compositeObj_of_mem hxX, augLagTargetOuter_def, charIndicator_of_notMem hz_feas,
          EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
    · rw [compositeObj_of_notMem_of_ne_bot hxX (hp.inGamma0.ne_bot _)]; exact le_top
  · have hAtt_seq := TopologicalSpace.tendstoPK_iff_forall_subseq_and_exists_tendsto.1
      (hGamma_h.tendstoGraphical_innerLimitingSubdiff
        (fun ν ↦ inGamma0_exactPenOuter hm (hθ_nn ν)) (inGamma0_augLagTargetOuter hm))
    rw [tendstoGraphical_iff, TopologicalSpace.tendstoPK_iff_forall_subseq_and_exists_tendsto]
    refine ⟨fun ⟨⟨x, y, z⟩, ⟨u, v, w⟩⟩ φ seq hφ hlim hseq ↦ ?_,
      fun ⟨⟨x, y, z⟩, ⟨u, v, w⟩⟩ ⟨hu_eq, hvy, a, b, ha, hb, hw⟩ ↦ ?_⟩
    · have hx := hlim.fst_nhds.fst_nhds; have hy := hlim.fst_nhds.snd_nhds.fst_nhds
      have hz := hlim.fst_nhds.snd_nhds.snd_nhds
      have hFx : Tendsto (fun k ↦ F (seq k).1.1) atTop (𝓝 (F x)) :=
        ((hp.locallyLipschitz.continuous.tendsto x).comp hx).congr fun _ ↦ rfl
      have hu : u = F x - z := tendsto_nhds_unique hlim.snd_nhds.fst_nhds
        ((hFx.sub hz).congr fun k ↦ ((hseq k).1).symm)
      have hvy : v + y ∈ innerLimitingSubdiff (augLagTargetOuter hm) z :=
        hAtt_seq.1 (z, v + y) φ (fun k ↦ ((seq k).1.2.2, (seq k).2.2.1 + (seq k).1.2.1)) hφ
          (hz.prodMk_nhds (hlim.snd_nhds.snd_nhds.fst_nhds.add hy)) fun k ↦ (hseq k).2.1
      have hFu : Tendsto (fun k ↦ F (seq k).1.1 - z) atTop (𝓝 u) := hu ▸ hFx.sub tendsto_const_nhds
      have hvy_k : Tendsto (fun k ↦ v + y - (seq k).1.2.1) atTop (𝓝 v) := by
        simpa only [add_sub_cancel_right] using (tendsto_const_nhds (x := v + y)).sub hy
      exact (isClosed_setValuedGraph_compositeOptMap hp).mem_of_tendsto
        ((hx.prodMk_nhds (hy.prodMk_nhds tendsto_const_nhds)).prodMk_nhds
          (hFu.prodMk_nhds (hvy_k.prodMk_nhds hlim.snd_nhds.snd_nhds.snd_nhds)))
        (Eventually.of_forall fun k ↦ ⟨rfl, by dsimp only; rwa [sub_add_cancel], (hseq k).2.2⟩)
    · dsimp only at hu_eq hvy ha hb hw
      obtain ⟨zvSeq, hzv_lim, hzv_ev⟩ := hAtt_seq.2 (z, v + y) hvy; have hz_seq := hzv_lim.fst_nhds
      have hv_seq : Tendsto (fun ν ↦ (zvSeq ν).2 - y) atTop (𝓝 v) := by
        simpa only [add_sub_cancel_right] using hzv_lim.snd_nhds.sub (tendsto_const_nhds (x := y))
      exact ⟨fun ν ↦ ((x, y, (zvSeq ν).1), (F x - (zvSeq ν).1, (zvSeq ν).2 - y, w)),
        (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hz_seq)).prodMk_nhds
          ((hu_eq ▸ (tendsto_const_nhds.sub hz_seq)).prodMk_nhds
            (hv_seq.prodMk_nhds tendsto_const_nhds)),
        hzv_ev.mono fun _ hν ↦ ⟨rfl, by dsimp only; rwa [sub_add_cancel], a, b, ha, hb, hw⟩⟩
/-- Vanishing subgradient graph excess for `exactPenOuter` when `2 * ρ ≤ θ` and `0 ≤ ρ`. -/
theorem exactPen_subdiff_excess_eq_zero (hm : 1 ≤ m) {θ ρ : ℝ} (hρ : 0 ≤ ρ) (hθ : 2 * ρ ≤ θ) :
    Metric.truncEdistExcess (2 * ρ)
      (setValuedGraph (innerLimitingSubdiff (fun z ↦ (exactPenOuter hm θ z : EReal))))
      (setValuedGraph (innerLimitingSubdiff (augLagTargetOuter hm))) = 0 := by
  refine Metric.truncEdistExcess_of_subset fun ⟨zν, vν⟩ ⟨hmem, hball⟩ ↦ ?_
  have hsub := (mem_innerLimitingSubdiff_iff_of_inGamma0
    (inGamma0_exactPenOuter hm (by linarith))).1 hmem |>.2
  dsimp only at hsub; let i0 : Fin m := ⟨0, hm⟩
  obtain ⟨hv0, hcoord⟩ := subdiff_sepTail_coord (hm := hm) (ψ := fun _ s ↦ θ * |s|) hsub
  have hv_norm : ‖vν‖ ≤ 2 * ρ := (le_max_right ‖zν‖ ‖vν‖).trans
    (by simpa [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] using hball)
  refine mem_subdiff_augLagTargetOuter_of_feasible (fun i hi ↦ ?_) hv0
  have hier : i ∈ Finset.univ.erase i0 := Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩
  have hle_norm : 1 + vν.ofLp i ^ 2 ≤ ‖vν‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, sum_univ_eq_add_erase i0]; simp_rw [Real.norm_eq_abs, sq_abs]
    rw [hv0, one_pow]; exact add_le_add le_rfl (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) hier)
  have hvi_lt : |vν.ofLp i| < θ := by
    have : |vν.ofLp i| ^ 2 < (2 * ρ) ^ 2 := by rw [sq_abs]; nlinarith [norm_nonneg vν]
    nlinarith [abs_nonneg (vν.ofLp i)]
  have htest := hcoord i hier (-zν.ofLp i)
  simp only [add_neg_cancel, abs_zero, mul_zero, zero_sub, neg_mul] at htest
  have hprod_le : θ * |zν.ofLp i| ≤ |zν.ofLp i| * |vν.ofLp i| :=
    (by linarith : θ * |zν.ofLp i| ≤ zν.ofLp i * vν.ofLp i).trans
      ((le_abs_self _).trans_eq (abs_mul _ _))
  by_contra hzi_ne; nlinarith [abs_pos.2 hzi_ne]
/-- Exactness inclusion for the exact `L₁` penalty method when `2 * ρ ≤ θ` and `0 ≤ δ ≤ ρ`. -/
theorem exactPen_approxSolSet_inter_subset
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hm : 1 ≤ m) {θ δ ε ρ : ℝ} (hp : IsCompositeProblem X (augLagTargetOuter hm) F)
    (hδ0 : 0 ≤ δ) (hδρ : δ ≤ ρ) (hε : δ ≤ ε) (hθ : 2 * ρ ≤ θ) :
    approxSolSet (compositeOptMap X (fun z ↦ (exactPenOuter hm θ z : EReal)) F) δ ∩
      Metric.closedBall 0 ρ ⊆ approxSolSet (compositeOptMap X (augLagTargetOuter hm) F) ε := by
  have hex := composite_sol_excess_le_of_subdiff_excess (ε := ε) hp hδ0 hδρ le_rfl (by linarith)
    (by rw [exactPen_subdiff_excess_eq_zero hm (hδ0.trans hδρ) hθ, ENNReal.ofReal_zero])
  rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hex
  exact (isClosed_approxSolSet_compositeOptMap hp ε).truncEdistExcess_eq_zero_iff.1 hex
/-! ### Homotopy Method Rate -/
/-- Continuous linear projection `(z_1, …, z_m) ↦ (z_1, …, z_{m-1})` from `ℝ^m` onto `ℝ^{m-1}`. -/
def homotopyInitProj (hm : 1 ≤ m) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m - 1)) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z ↦ WithLp.toLp 2 fun j : Fin (m - 1) ↦ z.ofLp ⟨j.1, by omega⟩
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
/-- Pointwise evaluation of `homotopyInitProj`. -/
theorem homotopyInitProj_def (hm : 1 ≤ m) (z : EuclideanSpace ℝ (Fin m)) (j : Fin (m - 1)) :
    (homotopyInitProj hm z).ofLp j = z.ofLp ⟨j.1, by omega⟩ := rfl
private def homotopyEmbed (yHat : EuclideanSpace ℝ (Fin (m - 1))) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i : Fin m ↦ if h : i.1 < m - 1 then yHat.ofLp ⟨i.1, h⟩ else 0)
private lemma homotopyProj_embed (hm : 1 ≤ m) (yHat : EuclideanSpace ℝ (Fin (m - 1))) :
    homotopyInitProj hm (homotopyEmbed yHat) = yHat := by
  ext j; simp [homotopyInitProj_def, homotopyEmbed, j.isLt]
private lemma sum_fin_split_last {hm : 1 ≤ m} (g : Fin m → ℝ) : ∑ i : Fin m, g i =
    (∑ j : Fin (m - 1), g ⟨j.1, by omega⟩) + g ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
  let iL : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  rw [sum_univ_eq_add_erase iL, add_comm]; refine congrArg (· + g iL)
    (Finset.sum_bij (fun j _ ↦ (⟨j.1, by omega⟩ : Fin m)) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · exact fun j _ ↦ Finset.mem_erase.2 ⟨fun h ↦ by
      have hj := j.isLt; have hv := congrArg Fin.val h; dsimp [iL] at hv; omega, Finset.mem_univ _⟩
  · exact fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
  · exact fun i hi ↦ ⟨⟨i.1, by
      have : i.1 ≠ m - 1 := fun h ↦ (Finset.mem_erase.1 hi).1 (Fin.ext h); omega⟩,
      Finset.mem_univ _, rfl⟩
private lemma inner_homotopyEmbed_left (hm : 1 ≤ m) (yHat : EuclideanSpace ℝ (Fin (m - 1)))
    (w : EuclideanSpace ℝ (Fin m)) :
    ⟪homotopyEmbed yHat, w⟫_ℝ = ⟪yHat, homotopyInitProj hm w⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, sum_fin_split_last (hm := hm)]
  simp [homotopyEmbed, homotopyInitProj_def]
private lemma norm_sq_homotopy_split (hm : 1 ≤ m) (w : EuclideanSpace ℝ (Fin m)) :
    ‖w‖ ^ 2 = ‖homotopyInitProj hm w‖ ^ 2 + w.ofLp ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, sum_fin_split_last (hm := hm)]
  simp [homotopyInitProj_def, Real.norm_eq_abs, sq_abs]
/-- Homotopy target outer potential `h(z) = hHat(z_1, …, z_{m-1})` on `EuclideanSpace ℝ (Fin m)`. -/
def homotopyTargetOuter (hm : 1 ≤ m) (hHat : EuclideanSpace ℝ (Fin (m - 1)) → EReal)
    (z : EuclideanSpace ℝ (Fin m)) : EReal := hHat (homotopyInitProj hm z)
/-- Definitional unfolding of `homotopyTargetOuter`. -/
theorem homotopyTargetOuter_def (hm : 1 ≤ m) (hHat : EuclideanSpace ℝ (Fin (m - 1)) → EReal)
    (z) : homotopyTargetOuter hm hHat z = hHat (homotopyInitProj hm z) := rfl
/-- Homotopy outer potential `h^ν(z) = (1 - λ) hHat(z_1, …, z_{m-1}) + λ z_m`. -/
def homotopyApproxOuter (hm : 1 ≤ m) (hHat : EuclideanSpace ℝ (Fin (m - 1)) → EReal) (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin m)) : EReal :=
  ((1 - lam : ℝ) : EReal) * hHat (homotopyInitProj hm z) +
    ((lam * z.ofLp ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : ℝ) : EReal)
/-- Definitional unfolding of `homotopyApproxOuter`. -/
theorem homotopyApproxOuter_def (hm : 1 ≤ m) (hHat) (lam : ℝ) (z) :
    homotopyApproxOuter hm hHat lam z = ((1 - lam : ℝ) : EReal) * hHat (homotopyInitProj hm z) +
      ((lam * z.ofLp ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : ℝ) : EReal) := rfl
/-- Homotopy subgradient-error rate factor `√(1 + (4ρ^2 - λ^2) / (1 - λ)^2)`. -/
def homotopyRateConst (ρ lam : ℝ) : ℝ := Real.sqrt (1 + (4 * ρ ^ 2 - lam ^ 2) / (1 - lam) ^ 2)
/-- Definitional unfolding of `homotopyRateConst`. -/
theorem homotopyRateConst_def (ρ lam : ℝ) :
    homotopyRateConst ρ lam = Real.sqrt (1 + (4 * ρ ^ 2 - lam ^ 2) / (1 - lam) ^ 2) := rfl
/-- When `hHat ∈ InGamma0`, `homotopyTargetOuter hm hHat` belongs to `InGamma0`. -/
theorem inGamma0_homotopyTargetOuter (hm : 1 ≤ m) {hHat : EuclideanSpace ℝ (Fin (m - 1)) → EReal}
    (hhHat : InGamma0 hHat) : InGamma0 (homotopyTargetOuter hm hHat) :=
  let ⟨y₀, hy₀⟩ := hhHat.exists_ne_top
  inGamma0_comp_continuousLinearMap hhHat (homotopyInitProj hm)
    ⟨homotopyEmbed y₀, by rwa [homotopyProj_embed]⟩
/-- When `hHat ∈ InGamma0` and `lam < 1`, `homotopyApproxOuter hm hHat lam` lies in `InGamma0`. -/
theorem inGamma0_homotopyApproxOuter (hm : 1 ≤ m) {hHat : EuclideanSpace ℝ (Fin (m - 1)) → EReal}
    {lam : ℝ} (hhHat : InGamma0 hHat) (hlam1 : lam < 1) :
    InGamma0 (homotopyApproxOuter hm hHat lam) := by
  have h1 := (inGamma0_homotopyTargetOuter hm hhHat).smul_pos (sub_pos.2 hlam1)
  have h2 : InGamma0 (fun z : EuclideanSpace ℝ (Fin m) ↦
      ((lam * z.ofLp ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : ℝ) : EReal)) :=
    inGamma0_coe_of_continuous_convexOn (continuous_const.mul (continuous_coord _))
      ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [smul_eq_mul]; ring_nf; rfl⟩
  let ⟨z₀, hz₀⟩ := h1.exists_ne_top; exact h1.add_of_exists_ne_top h2 ⟨z₀, hz₀, EReal.coe_ne_top _⟩
/-- Subgradient graph excess bound for `homotopyApproxOuter` when `0 < λ < 1` and `λ / 2 ≤ ρ`. -/
theorem homotopy_subdiff_excess_le (hm : 1 ≤ m) {hHat : EuclideanSpace ℝ (Fin (m - 1)) → EReal}
    {lam ρ : ℝ} (hhHat : InGamma0 hHat) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hρ : lam / 2 ≤ ρ) :
    Metric.truncEdistExcess (2 * ρ)
      (setValuedGraph (innerLimitingSubdiff (homotopyApproxOuter hm hHat lam)))
      (setValuedGraph (innerLimitingSubdiff (homotopyTargetOuter hm hHat))) ≤
    ENNReal.ofReal (homotopyRateConst ρ lam * lam) := by
  rw [Metric.truncEdistExcess_le_iff]; rintro ⟨zν, vν⟩ hmem hdist
  have h1mlam : 0 < 1 - lam := sub_pos.2 hlam1
  obtain ⟨htop_ν, hsub⟩ :=
    (mem_innerLimitingSubdiff_iff_of_inGamma0 (inGamma0_homotopyApproxOuter hm hhHat hlam1)).1 hmem
  dsimp only at htop_ν hsub; let iL : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  have htop_hat : hHat (homotopyInitProj hm zν) ≠ ⊤ := fun ht ↦ htop_ν (by
    rw [homotopyApproxOuter_def, ht, EReal.coe_mul_top_of_pos h1mlam,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)])
  set r₀ : ℝ := (hHat (homotopyInitProj hm zν)).toReal
  have hr₀ : hHat (homotopyInitProj hm zν) = (r₀ : EReal) :=
    (EReal.coe_toReal htop_hat (hhHat.ne_bot _)).symm
  have hv_last : vν.ofLp iL = lam := by
    have hstep : ∀ t : ℝ, t * vν.ofLp iL ≤ t * lam := fun t ↦ by
      let z' : EuclideanSpace ℝ (Fin m) := zν + t • EuclideanSpace.single iL 1
      have hproj_eq : homotopyInitProj hm z' = homotopyInitProj hm zν := by
        ext j; have hne : (⟨j.1, by omega⟩ : Fin m) ≠ iL := fun heq ↦ by
          have hj := j.isLt; have hv := congrArg Fin.val heq; dsimp [iL] at hv; omega
        simp [z', homotopyInitProj_def, hne]
      have hi := hsub z'; rw [homotopyApproxOuter_def, homotopyApproxOuter_def, hproj_eq, hr₀,
        ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
        at hi
      have hin : ⟪vν, z' - zν⟫_ℝ = t * vν.ofLp iL := by
        dsimp [z']; rw [add_sub_cancel_left, inner_smul_single_right]
      have hl : z'.ofLp iL = zν.ofLp iL + t := (by simp [z']); rw [hin, hl] at hi; linarith
    linarith [hstep 1, hstep (-1)]
  let yHat : EuclideanSpace ℝ (Fin (m - 1)) := (1 - lam)⁻¹ • homotopyInitProj hm vν
  have hyHat_mem : yHat ∈ innerLimitingSubdiff hHat (homotopyInitProj hm zν) := by
    rw [mem_innerLimitingSubdiff_iff_of_inGamma0 hhHat]; refine ⟨htop_hat, fun w ↦ ?_⟩
    rcases eq_or_ne (hHat w) ⊤ with hw | hw; · rw [hw]; exact le_top
    · set rw : ℝ := (hHat w).toReal
      have hrw : hHat w = (rw : EReal) := (EReal.coe_toReal hw (hhHat.ne_bot w)).symm
      let z' : EuclideanSpace ℝ (Fin m) := homotopyEmbed (w - homotopyInitProj hm zν) + zν
      have hpz : homotopyInitProj hm z' = w := by rw [map_add, homotopyProj_embed, sub_add_cancel]
      have hlz : z'.ofLp iL = zν.ofLp iL := by simp [z', iL, homotopyEmbed]
      have hi := hsub z'; rw [homotopyApproxOuter_def, homotopyApproxOuter_def, hpz, hlz, hr₀, hrw,
        ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hi
      have hin : ⟪vν, z' - zν⟫_ℝ = (1 - lam) * ⟪yHat, w - homotopyInitProj hm zν⟫_ℝ := by
        rw [add_sub_cancel_right, real_inner_comm, inner_homotopyEmbed_left hm, real_inner_comm]
        dsimp [yHat]; rw [inner_smul_left]; simp [mul_inv_cancel_left₀ h1mlam.ne']
      rw [hin] at hi; rw [hr₀, hrw, ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact le_of_mul_le_mul_left (by linarith :
        (1 - lam) * (r₀ + ⟪yHat, w - homotopyInitProj hm zν⟫_ℝ) ≤ (1 - lam) * rw) h1mlam
  let vBar : EuclideanSpace ℝ (Fin m) := homotopyEmbed yHat
  have hvBar_mem : (zν, vBar) ∈
      setValuedGraph (innerLimitingSubdiff (homotopyTargetOuter hm hHat)) := by
    rw [mem_setValuedGraph_iff,
      mem_innerLimitingSubdiff_iff_of_inGamma0 (inGamma0_homotopyTargetOuter hm hhHat)]
    refine ⟨htop_hat, fun z' ↦ ?_⟩; rw [homotopyTargetOuter_def, homotopyTargetOuter_def,
      inner_homotopyEmbed_left hm yHat (z' - zν), map_sub]
    exact (mem_innerLimitingSubdiff_iff_of_inGamma0 hhHat).1 hyHat_mem |>.2 (homotopyInitProj hm z')
  refine (Metric.infEDist_le_edist_of_mem hvBar_mem).trans ?_
  rw [Prod.edist_eq, edist_self, max_eq_right zero_le, edist_dist, dist_eq_norm]
  refine ENNReal.ofReal_le_ofReal ?_; dsimp only
  have hv_norm : ‖vν‖ ≤ 2 * ρ :=
    (le_max_right ‖zν‖ ‖vν‖).trans (by simpa [dist_zero_right, Prod.norm_def] using hdist)
  have hproj_vν : homotopyInitProj hm vν = (1 - lam) • yHat := by
    dsimp [yHat]; rw [smul_smul, mul_inv_cancel₀ h1mlam.ne', one_smul]
  have hyHat_sq : ‖yHat‖ ^ 2 ≤ (4 * ρ ^ 2 - lam ^ 2) / (1 - lam) ^ 2 := by
    have hsp := norm_sq_homotopy_split hm vν
    rw [hproj_vν, norm_smul, Real.norm_of_nonneg h1mlam.le, mul_pow, hv_last] at hsp
    rw [le_div_iff₀ (pow_pos h1mlam 2)]; nlinarith [norm_nonneg vν]
  have hdiff_sq : ‖vν - vBar‖ ^ 2 ≤ (homotopyRateConst ρ lam * lam) ^ 2 := by
    have hsp := norm_sq_homotopy_split hm (vν - vBar)
    have hp_diff : homotopyInitProj hm (vν - vBar) = (-lam) • yHat := by
      rw [map_sub, hproj_vν, homotopyProj_embed]; ext j; simp [smul_eq_mul]; ring
    have hl_diff : (vν - vBar).ofLp iL = lam := by simp [vBar, iL, hv_last, homotopyEmbed]
    rw [hp_diff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hlam0, mul_pow, hl_diff] at hsp
    rw [mul_pow, homotopyRateConst_def, Real.sq_sqrt (add_nonneg zero_le_one
      (div_nonneg (by nlinarith) (sq_nonneg _)))]; nlinarith [pow_pos hlam0 2]
  have hrhs_nn : 0 ≤ homotopyRateConst ρ lam * lam := mul_nonneg (Real.sqrt_nonneg _) hlam0.le
  nlinarith [norm_nonneg (vν - vBar)]
/-- Quantitative approximate-solution excess bound for the homotopy method when `0 < λ < 1`. -/
theorem homotopy_approxSolSet_excess_le {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hm : 1 ≤ m)
    {hHat : EuclideanSpace ℝ (Fin (m - 1)) → EReal} {lam δ ε ρ : ℝ} (hhHat : InGamma0 hHat)
    (hp : IsCompositeProblem X (homotopyTargetOuter hm hHat) F) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hδ0 : 0 ≤ δ) (hδρ : δ ≤ ρ) (hρ : lam / 2 ≤ ρ) (hε : δ + homotopyRateConst ρ lam * lam ≤ ε) :
    Metric.truncEdistExcess ρ
      (approxSolSet (compositeOptMap X (homotopyApproxOuter hm hHat lam) F) δ)
      (approxSolSet (compositeOptMap X (homotopyTargetOuter hm hHat) F) ε) ≤
    ENNReal.ofReal (homotopyRateConst ρ lam * lam) :=
  composite_sol_excess_le_of_subdiff_excess hp hδ0 hδρ (mul_nonneg (Real.sqrt_nonneg _) hlam0.le) hε
    (homotopy_subdiff_excess_le hm hhHat hlam0 hlam1 hρ)
end Papers.arxiv_2201_05250
