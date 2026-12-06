module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ibrahim Ekren, Xin Zhang,
   "A PDE approach for regret bounds under partial monitoring", arXiv:2209.01256,
   https://arxiv.org/abs/2209.01256. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.LinearDerivative.Basic
public import Papers.arxiv_2209_01256.Basic

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic

/-!
# Parabolic Rescaling, Scaled Belief Update, and Dynamic Programming Principle

This module formalizes the parabolic rescaling $u^T(s, m)$ of the partial-monitoring game value,
the scaled Bayesian belief update $A^{a, m}_{\pm i, \sqrt{T}}$ on $\mathcal{P}_2(\mathbb{R}^K)$,
the rescaled dynamic programming principle, and translation equivariance in
the direction $\mathbf{1} \in \mathbb{R}^K$ (`BEZ_verification_sep1.tex` Section 3, lines 407–428
and 550–553) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_01256.rescaledValueFun`, `Papers.arxiv_2209_01256.rescaledValueFun_one`:
  parabolic rescaled game value $u^T(s, m)$ and terminal condition at $s = 1$.
- `Papers.arxiv_2209_01256.rescaledUpdate`, `Papers.arxiv_2209_01256.rescaledUpdateW`:
  scaled conditional belief update $A^{a, m}_{\pm i, \sqrt{T}}$ in $\mathcal{P}(\mathbb{R}^K)$
  and $\mathcal{P}_2(\mathbb{R}^K)$.
- `Papers.arxiv_2209_01256.dist_rescaledUpdateW_le`,
  `Papers.arxiv_2209_01256.tendsto_rescaledUpdateW`: $W_2$ convergence
  $A^{a, m}_{y, \sqrt{T}} \to m$ as $T \to \infty$.
- `Papers.arxiv_2209_01256.rescaledValueFun_dpp`: rescaled dynamic programming principle.
- `Papers.arxiv_2209_01256.valueFun_shift`, `Papers.arxiv_2209_01256.rescaledValueFun_shift`:
  translation equivariance along $\mathbf{1} \in \mathbb{R}^K$.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Set
open scoped Topology NNReal ENNReal InnerProductSpace BigOperators

namespace Papers.arxiv_2209_01256

private abbrev E (K : ℕ) : Type := EuclideanSpace ℝ (Fin K)
private abbrev P₂ (K : ℕ) : Type := TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K))
private abbrev Prob (K : ℕ) : Type := ProbabilityMeasure (EuclideanSpace ℝ (Fin K))
private abbrev Meas (K : ℕ) : Type := Measure (EuclideanSpace ℝ (Fin K))

/-! ### Section 1: Parabolic Rescaling, Scaled Update, DPP, and Shift Equivariance -/

section RescalingAndDPP

/-- Parabolic rescaled game value $u^T(s, m) = T^{-1/2} v_T(\lceil s T \rceil, m^{*\sqrt{T}})$.
-/
@[expose] def rescaledValueFun {K : ℕ} (T : ℕ) (s : ℝ)
    (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) : ℝ :=
  (Real.sqrt T)⁻¹ * valueGame T (Nat.ceil (s * T)) (scaleMeasure m (Real.sqrt T))

/-- Unfolding formula for `rescaledValueFun`. -/
lemma rescaledValueFun_def {K : ℕ} (T : ℕ) (s : ℝ)
    (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
    rescaledValueFun T s m =
      (Real.sqrt T)⁻¹ * valueGame T (Nat.ceil (s * T)) (scaleMeasure m (Real.sqrt T)) := rfl

/-- Evaluation of `rescaledValueFun` at grid times $n / T$ for $0 < T$. -/
lemma rescaledValueFun_nat_div {K T : ℕ} (hT : 0 < T) (n : ℕ)
    (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
    rescaledValueFun T ((n : ℝ) / (T : ℝ)) m =
      (Real.sqrt T)⁻¹ * valueGame T n (scaleMeasure m (Real.sqrt T)) := by
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  rw [rescaledValueFun_def, div_mul_cancel₀ _ hTne, Nat.ceil_natCast]

/-- Expressing `valueGame` in terms of `rescaledValueFun` for $0 < T$. -/
lemma valueGame_eq_sqrt_mul_rescaledValueFun {K T : ℕ} (hT : 0 < T) (s : ℝ)
    (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
    valueGame T (Nat.ceil (s * T)) m =
      Real.sqrt T * rescaledValueFun T s (scaleMeasure m ((Real.sqrt T)⁻¹)) := by
  have hsqrt : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)).ne'
  rw [rescaledValueFun_def, scaleMeasure_mul, mul_inv_cancel₀ hsqrt, scaleMeasure_one,
    ← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul]

private lemma valueFun_zero_eq {K : ℕ} (m : Prob K)
    (hm : Integrable (maxCoord (K := K)) (m : Meas K)) :
    valueFun 0 m = ∫ x, maxCoord x ∂(m : Meas K) := by
  let β₀ : ForecasterStrategy K 0 := fun s ↦ s.elim0
  let α₀ : AdvStrategy K 0 := fun s ↦ s.elim0
  have hsup : ∀ β : ForecasterStrategy K 0,
      sSup (Set.range fun α : AdvStrategy K 0 ↦ regret 0 m α β) =
        ∫ x, maxCoord x ∂(m : Meas K) := fun β ↦ by
    apply le_antisymm
    · refine csSup_le ⟨_, ⟨α₀, rfl⟩⟩ ?_; rintro _ ⟨α, rfl⟩; simp [regret_zero]
    · exact (regret_zero m α₀ β).symm.le.trans (le_csSup (bddAbove_regret 0 m hm β) ⟨α₀, rfl⟩)
  change sInf (Set.range fun β : ForecasterStrategy K 0 ↦
    sSup (Set.range fun α : AdvStrategy K 0 ↦ regret 0 m α β)) = _
  simp_rw [hsup]
  apply le_antisymm
  · exact csInf_le ⟨_, by rintro _ ⟨β, rfl⟩; exact le_rfl⟩ ⟨β₀, rfl⟩
  · exact le_csInf ⟨_, ⟨β₀, rfl⟩⟩ (by rintro _ ⟨β, rfl⟩; exact le_rfl)

/-- Terminal condition $u^T(1, m) = \int \max_i x^i \, dm$ for $0 < T$ and `maxCoord`
integrable under $m$. -/
lemma rescaledValueFun_one {K T : ℕ} (hT : 0 < T)
    (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (hm : Integrable (maxCoord (K := K)) (m : Measure (EuclideanSpace ℝ (Fin K)))) :
    rescaledValueFun T 1 m = ∫ x, maxCoord x ∂(m : Measure (EuclideanSpace ℝ (Fin K))) := by
  have hsqrt : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)).ne'
  have hm_scale : Integrable (maxCoord (K := K)) (scaleMeasure m (Real.sqrt T) : Meas K) := by
    rw [toMeasure_scaleMeasure]
    refine (integrable_map_measure (continuous_maxCoord K).aestronglyMeasurable
      (continuous_const_smul _).measurable.aemeasurable).mpr ?_
    simp_rw [Function.comp_def, maxCoord_smul_nonneg _ (Real.sqrt_nonneg T)]
    exact hm.const_mul _
  rw [rescaledValueFun_def, one_mul, Nat.ceil_natCast]
  change (Real.sqrt T)⁻¹ * valueFun (T - T) (scaleMeasure m (Real.sqrt T)) = _
  rw [Nat.sub_self, valueFun_zero_eq _ hm_scale,
    integral_scaleMeasure _ _ (continuous_maxCoord K).aestronglyMeasurable]
  simp_rw [maxCoord_smul_nonneg _ (Real.sqrt_nonneg _)]
  rw [integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hsqrt, one_mul]

/-- Scaled Bayesian update $A^{a, m}_{y, \sqrt{T}}$ at horizon $T$. -/
@[expose] def rescaledUpdate {K : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (a : AdvDist K) (y : Signal K) (T : ℕ) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin K)) :=
  scaleMeasure (updateBelief (scaleMeasure m (Real.sqrt T)) a y) ((Real.sqrt T)⁻¹)

/-- Unfolding formula for `rescaledUpdate`. -/
lemma rescaledUpdate_def {K : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (a : AdvDist K) (y : Signal K) (T : ℕ) :
    rescaledUpdate m a y T =
      scaleMeasure (updateBelief (scaleMeasure m (Real.sqrt T)) a y) ((Real.sqrt T)⁻¹) := rfl

/-- When $\hat{a}(y) = 0$, the scaled update reduces to the Dirac mass at $0$. -/
lemma rescaledUpdate_eq_zero {K : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (a : AdvDist K) {y : Signal K} (hy : hatAdv a y = 0) (T : ℕ) :
    rescaledUpdate m a y T = diracProba 0 := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [rescaledUpdate_def, toMeasure_scaleMeasure, toMeasure_updateBelief_eq_zero _ hy,
    Measure.map_dirac' (continuous_const_smul _).measurable, smul_zero]
  simp [diracProba]

private lemma map_finset_sum_measure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ι : Type*} (s : Finset ι) (μ : ι → Measure α) {f : α → β} (hf : Measurable f) :
    (∑ i ∈ s, μ i).map f = ∑ i ∈ s, (μ i).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Measure.map_add _ _ hf, ih, Finset.sum_insert hi]

/-- Measure formula for `rescaledUpdate` when $0 < T$ and $\hat{a}(y) \neq 0$. -/
lemma toMeasure_rescaledUpdate_of_ne_zero {K T : ℕ} (hT : 0 < T)
    (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (a : AdvDist K) {y : Signal K} (hy : hatAdv a y ≠ 0) :
    (rescaledUpdate m a y T : Measure (EuclideanSpace ℝ (Fin K))) =
      ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf y.1 j = y),
        ENNReal.ofReal (a.1 j / hatAdv a y) •
          (shiftMeasure m ((Real.sqrt T)⁻¹ • stepVec y.1 j) :
            Measure (EuclideanSpace ℝ (Fin K))) := by
  have hsqrt : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)).ne'
  rw [rescaledUpdate_def, toMeasure_scaleMeasure, toMeasure_updateBelief_of_ne_zero _ hy,
    map_finset_sum_measure _ _ (continuous_const_smul _).measurable]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Measure.map_smul _ (continuous_const_smul _).measurable.aemeasurable]
  congr 1
  change (scaleMeasure (shiftMeasure (scaleMeasure m (Real.sqrt T)) (stepVec y.1 j))
    ((Real.sqrt T)⁻¹) : Meas K) = _
  rw [scaleMeasure_shiftMeasure, scaleMeasure_mul, inv_mul_cancel₀ hsqrt, scaleMeasure_one]

/-- Positive-signal specialization of `toMeasure_rescaledUpdate_of_ne_zero`. -/
lemma toMeasure_rescaledUpdate_pos {K T : ℕ} (hT : 0 < T)
    (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (a : AdvDist K) {i : Fin K} (hy : hatAdv a (i, true) ≠ 0) :
    (rescaledUpdate m a (i, true) T : Measure (EuclideanSpace ℝ (Fin K))) =
      ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∈ j),
        ENNReal.ofReal (a.1 j / hatAdv a (i, true)) •
          (shiftMeasure m (-((Real.sqrt T)⁻¹ • subsetVec K jᶜ)) :
            Measure (EuclideanSpace ℝ (Fin K))) := by
  rw [toMeasure_rescaledUpdate_of_ne_zero hT m a hy]
  have hfil : Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf i j = (i, true)) =
      Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∈ j) := by
    ext j; simp [signalOf_def]
  rw [hfil]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  rw [stepVec_of_mem hj, smul_neg]

/-- Negative-signal specialization of `toMeasure_rescaledUpdate_of_ne_zero`. -/
lemma toMeasure_rescaledUpdate_neg {K T : ℕ} (hT : 0 < T)
    (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (a : AdvDist K) {i : Fin K} (hy : hatAdv a (i, false) ≠ 0) :
    (rescaledUpdate m a (i, false) T : Measure (EuclideanSpace ℝ (Fin K))) =
      ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∉ j),
        ENNReal.ofReal (a.1 j / hatAdv a (i, false)) •
          (shiftMeasure m ((Real.sqrt T)⁻¹ • subsetVec K j) :
            Measure (EuclideanSpace ℝ (Fin K))) := by
  rw [toMeasure_rescaledUpdate_of_ne_zero hT m a hy]
  have hfil : Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf i j = (i, false)) =
      Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∉ j) := by
    ext j; simp [signalOf_def]
  rw [hfil]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  rw [stepVec_of_not_mem hj]

/-- `rescaledUpdate` preserves finite $p$-moments for every $p \in [0, \infty]$. -/
lemma hasFiniteMoment_rescaledUpdate {K : ℕ} {p : ℝ≥0∞}
    {m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))}
    (hm : TauCeti.HasFiniteMoment p (m : Measure (EuclideanSpace ℝ (Fin K))))
    (a : AdvDist K) (y : Signal K) (T : ℕ) :
    TauCeti.HasFiniteMoment p (rescaledUpdate m a y T : Measure (EuclideanSpace ℝ (Fin K))) :=
  hasFiniteMoment_scaleMeasure
    (hasFiniteMoment_updateBelief (hasFiniteMoment_scaleMeasure hm _) a y) _

/-- Integral formula against `rescaledUpdate` for $0 < T$ and $0 < \hat{a}(y)$ when $f$ is
continuous and integrable under `rescaledUpdate m a y T`. -/
lemma integral_rescaledUpdate_of_pos {K T : ℕ} (hT : 0 < T)
    (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    {a : AdvDist K} {y : Signal K} (hy : 0 < hatAdv a y)
    {f : EuclideanSpace ℝ (Fin K) → ℝ} (hcont : Continuous f)
    (hf : Integrable f (rescaledUpdate m a y T : Measure (EuclideanSpace ℝ (Fin K)))) :
    ∫ x, f x ∂(rescaledUpdate m a y T : Measure (EuclideanSpace ℝ (Fin K))) =
      ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf y.1 j = y),
        (a.1 j / hatAdv a y) *
          ∫ x, f (x + (Real.sqrt T)⁻¹ • stepVec y.1 j)
            ∂(m : Measure (EuclideanSpace ℝ (Fin K))) := by
  have hrew : (rescaledUpdate m a y T : Meas K) =
      ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf y.1 j = y),
        ENNReal.ofReal (a.1 j / hatAdv a y) •
          (shiftMeasure m ((Real.sqrt T)⁻¹ • stepVec y.1 j) : Meas K) :=
    toMeasure_rescaledUpdate_of_ne_zero hT m a hy.ne'
  rw [hrew, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (div_nonneg (a.2.nonneg j) hy.le),
      integral_shiftMeasure m _ hcont.aestronglyMeasurable]
  · intro j hj
    have hle : ENNReal.ofReal (a.1 j / hatAdv a y) •
        (shiftMeasure m ((Real.sqrt T)⁻¹ • stepVec y.1 j) : Meas K) ≤
        (rescaledUpdate m a y T : Meas K) := by
      rw [hrew]
      exact Finset.single_le_sum (f := fun j ↦ ENNReal.ofReal (a.1 j / hatAdv a y) •
        (shiftMeasure m ((Real.sqrt T)⁻¹ • stepVec y.1 j) : Meas K)) (fun _ _ ↦ bot_le) hj
    exact hf.mono_measure hle

/-- Scaled Bayesian update bundled as an element of $\mathcal{P}_2(\mathbb{R}^K)$. -/
def rescaledUpdateW {K : ℕ} (m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)))
    (a : AdvDist K) (y : Signal K) (T : ℕ) :
    TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) :=
  TauCeti.WassersteinSpace.mk (rescaledUpdate (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    a y T) (hasFiniteMoment_rescaledUpdate m.hasFiniteMoment a y T)

/-- Coercion of `rescaledUpdateW` to `ProbabilityMeasure`. -/
@[simp, grind =]
lemma coe_rescaledUpdateW {K : ℕ}
    (m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)))
    (a : AdvDist K) (y : Signal K) (T : ℕ) :
    ((rescaledUpdateW m a y T : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))) =
      rescaledUpdate (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) a y T :=
  TauCeti.WassersteinSpace.coe_mk _ _

private lemma sum_weights_sigSet {K : ℕ} {a : AdvDist K} {y : Signal K} (hy : 0 < hatAdv a y) :
    ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf y.1 j = y),
      (a.1 j / hatAdv a y) = 1 := by
  rw [← Finset.sum_div, ← hatAdv_def, div_self hy.ne']

/-- $W_2$-distance bound $W_2(A^{a, m}_{y, \sqrt{T}}, m) \le \sqrt{K / T}$ for $0 < T$ and
$\hat{a}(y) > 0$. -/
lemma dist_rescaledUpdateW_le {K T : ℕ} (hT : 0 < T)
    (m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)))
    {a : AdvDist K} {y : Signal K} (hy : 0 < hatAdv a y) :
    dist (rescaledUpdateW m a y T) m ≤ Real.sqrt K / Real.sqrt T := by
  let S := Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf y.1 j = y)
  let w : Finset (Fin K) → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (a.1 j / hatAdv a y)
  let μ : Meas K := ((m : Prob K) : Meas K)
  have hw_sum : ∑ j ∈ S, w j = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ div_nonneg (a.2.nonneg j) hy.le),
      sum_weights_sigSet hy, ENNReal.ofReal_one]
  have hμ_sum : ∑ j ∈ S, w j • μ = μ := by
    rw [← Finset.sum_smul, hw_sum, one_smul]
  have hup_edist : ∀ j, TauCeti.wassersteinEDist 2
      (shiftMeasure (m : Prob K) ((Real.sqrt T)⁻¹ • stepVec y.1 j) : Meas K) μ ≤
      ENNReal.ofReal (Real.sqrt K / Real.sqrt T) := fun j ↦ by
    let v := (Real.sqrt T)⁻¹ • stepVec y.1 j
    rw [TauCeti.wassersteinEDist_comm measurable_edist, toMeasure_shiftMeasure]
    refine (TauCeti.wassersteinEDist_map_le measurable_edist
      (continuous_add_const v).measurable.aemeasurable 2).trans ?_
    have hv_norm : ‖v‖ ≤ Real.sqrt K / Real.sqrt T := by
      dsimp only [v]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (norm_stepVec_le y.1 j) (Real.sqrt_nonneg _)
    have hconst : eLpNorm (fun _ : E K ↦ ENNReal.ofReal (Real.sqrt K / Real.sqrt T)) 2 μ =
        ENNReal.ofReal (Real.sqrt K / Real.sqrt T) := by
      have : IsProbabilityMeasure μ := (m : Prob K).prop
      rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero μ)]; simp
    have hmeas_ed : AEStronglyMeasurable (fun x : E K ↦ edist x (x + v)) μ :=
      (continuous_edist.comp (continuous_id.prodMk (continuous_add_const v))).aestronglyMeasurable
    refine (eLpNorm_mono_eNorm hmeas_ed (fun x ↦ ?_)).trans_eq hconst
    simp only [eNorm_eq_self, eDist_eq_eNorm_sub, sub_add_cancel_left, ← ofReal_norm, norm_neg]
    exact ENNReal.ofReal_le_ofReal hv_norm
  have hmix := TauCeti.wassersteinEDist_finset_sum_smul_rpow_le (p := 2) measurable_edist
    two_ne_zero ENNReal.ofNat_ne_top S (a := w) (fun j _ ↦ ENNReal.ofReal_ne_top)
    (fun j ↦ (shiftMeasure (m : Prob K) ((Real.sqrt T)⁻¹ • stepVec y.1 j) : Meas K))
    (fun _ ↦ μ)
  rw [TauCeti.WassersteinSpace.dist_def, coe_rescaledUpdateW]
  change (TauCeti.wassersteinEDist 2 ((rescaledUpdate (m : Prob K) a y T : Prob K) : Meas K)
    μ).toReal ≤ _
  have hbound : TauCeti.wassersteinEDist 2 ((rescaledUpdate (m : Prob K) a y T : Prob K) : Meas K)
      μ ^ 2 ≤ ENNReal.ofReal (Real.sqrt K / Real.sqrt T) ^ 2 := by
    rw [toMeasure_rescaledUpdate_of_ne_zero hT (m : Prob K) a hy.ne']
    rw [hμ_sum] at hmix
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hmix
    refine hmix.trans ?_
    calc ∑ j ∈ S, w j * TauCeti.wassersteinEDist 2
          (shiftMeasure (m : Prob K) ((Real.sqrt T)⁻¹ • stepVec y.1 j) : Meas K) μ ^ 2
        ≤ ∑ j ∈ S, w j * ENNReal.ofReal (Real.sqrt K / Real.sqrt T) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ bot_le
          exact pow_le_pow_left' (hup_edist j) 2
      _ = ENNReal.ofReal (Real.sqrt K / Real.sqrt T) ^ 2 := by
          rw [← Finset.sum_mul, hw_sum, one_mul]
  have hsq : (TauCeti.wassersteinEDist 2
      ((rescaledUpdate (m : Prob K) a y T : Prob K) : Meas K) μ).toReal ^ 2 ≤
      (Real.sqrt K / Real.sqrt T) ^ 2 := by
    have htoReal := ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hbound
    rw [ENNReal.toReal_pow, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity)] at htoReal
    exact htoReal
  exact le_of_sq_le_sq hsq (by positivity)

/-- Convergence $A^{a, m}_{y, \sqrt{T}} \to m$ in $\mathcal{P}_2(\mathbb{R}^K)$ as $T \to \infty$
whenever $\hat{a}(y) > 0$. -/
lemma tendsto_rescaledUpdateW {K : ℕ}
    (m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)))
    {a : AdvDist K} {y : Signal K} (hy : 0 < hatAdv a y) :
    Tendsto (fun T : ℕ ↦ rescaledUpdateW m a y T) atTop (𝓝 m) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
    (eventually_ge_atTop 1 |>.mono fun T hT ↦ dist_rescaledUpdateW_le hT m hy) ?_
  have hsqrt : Tendsto (fun T : ℕ ↦ Real.sqrt (T : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  simpa using tendsto_const_nhds.div_atTop hsqrt

private lemma ceil_sub_one_add_one {x : ℝ} (hx : 0 < x) : Nat.ceil (x - 1) + 1 = Nat.ceil x := by
  by_cases hx1 : x ≤ 1
  · have h0 : Nat.ceil (x - 1) = 0 := Nat.ceil_eq_zero.mpr (by linarith)
    have h1 : Nat.ceil x = 1 :=
      le_antisymm (Nat.ceil_le.mpr (by simpa using hx1)) (Nat.ceil_pos.mpr hx)
    omega
  · push Not at hx1
    have hpos : 0 < Nat.ceil x := Nat.ceil_pos.mpr hx
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hle1 : Nat.ceil (x - 1) ≤ k := Nat.ceil_le.mpr (by
      have hcx : x ≤ Nat.ceil x := Nat.le_ceil x
      rw [hk] at hcx; push_cast at hcx; linarith)
    have hle2 : Nat.ceil x ≤ Nat.ceil (x - 1) + 1 := Nat.ceil_le.mpr (by
      have hcx1 : x - 1 ≤ Nat.ceil (x - 1) := Nat.le_ceil _
      push_cast; linarith)
    omega

private lemma mul_sSup_range_eq {ι : Type*} [Nonempty ι] {c : ℝ} (hc : 0 < c) {f : ι → ℝ}
    (hf : BddAbove (Set.range f)) :
    c * sSup (Set.range f) = sSup (Set.range fun x ↦ c * f x) := by
  obtain ⟨B, hB⟩ := hf
  have hB' : BddAbove (Set.range fun x ↦ c * f x) :=
    ⟨c * B, by rintro _ ⟨x, rfl⟩; exact mul_le_mul_of_nonneg_left (hB ⟨x, rfl⟩) hc.le⟩
  apply le_antisymm
  · obtain ⟨x₀⟩ := ‹Nonempty ι›
    rw [mul_comm, ← le_div_iff₀ hc]
    refine csSup_le ⟨_, ⟨x₀, rfl⟩⟩ ?_
    rintro _ ⟨x, rfl⟩
    rw [le_div_iff₀ hc, mul_comm]
    exact le_csSup hB' ⟨x, rfl⟩
  · obtain ⟨x₀⟩ := ‹Nonempty ι›
    refine csSup_le ⟨_, ⟨x₀, rfl⟩⟩ ?_
    rintro _ ⟨x, rfl⟩
    exact mul_le_mul_of_nonneg_left (le_csSup ⟨B, hB⟩ ⟨x, rfl⟩) hc.le

private lemma mul_sInf_range_eq {ι : Type*} [Nonempty ι] {c : ℝ} (hc : 0 < c) {f : ι → ℝ}
    (hf : BddBelow (Set.range f)) :
    c * sInf (Set.range f) = sInf (Set.range fun x ↦ c * f x) := by
  obtain ⟨B, hB⟩ := hf
  have hB' : BddBelow (Set.range fun x ↦ c * f x) :=
    ⟨c * B, by rintro _ ⟨x, rfl⟩; exact mul_le_mul_of_nonneg_left (hB ⟨x, rfl⟩) hc.le⟩
  apply le_antisymm
  · obtain ⟨x₀⟩ := ‹Nonempty ι›
    refine le_csInf ⟨_, ⟨x₀, rfl⟩⟩ ?_
    rintro _ ⟨x, rfl⟩
    exact mul_le_mul_of_nonneg_left (csInf_le ⟨B, hB⟩ ⟨x, rfl⟩) hc.le
  · obtain ⟨x₀⟩ := ‹Nonempty ι›
    rw [mul_comm, ← div_le_iff₀ hc]
    refine le_csInf ⟨_, ⟨x₀, rfl⟩⟩ ?_
    rintro _ ⟨x, rfl⟩
    rw [div_le_iff₀ hc, mul_comm]
    exact csInf_le hB' ⟨x, rfl⟩

private lemma abs_integral_maxCoord_updateBelief_le {K : ℕ} (m : Prob K)
    (hm : Integrable (fun x : E K ↦ |maxCoord x|) (m : Meas K)) (a : AdvDist K) (y : Signal K) :
    ∫ x, |maxCoord x| ∂(updateBelief m a y : Meas K) ≤
      ∫ x, |maxCoord x| ∂(m : Meas K) + Real.sqrt K := by
  by_cases hy0 : hatAdv a y = 0
  · rw [toMeasure_updateBelief_eq_zero m hy0, integral_dirac]
    simp only [maxCoord_zero, abs_zero]
    exact add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (Real.sqrt_nonneg _)
  · have hy : 0 < hatAdv a y := lt_of_le_of_ne (hatAdv_nonneg a y) (Ne.symm hy0)
    have hm' : Integrable (maxCoord (K := K)) (m : Meas K) :=
      hm.mono (continuous_maxCoord K).aestronglyMeasurable (.of_forall fun _ ↦ by simp)
    rw [integral_updateBelief_of_pos m hy fun j _ ↦ by
      rw [toMeasure_shiftMeasure]
      have hmeas_abs : AEStronglyMeasurable
          (fun x : E K ↦ |maxCoord x|) ((m : Meas K).map (· + stepVec y.1 j)) :=
        (continuous_abs.comp (continuous_maxCoord K)).aestronglyMeasurable
      refine (integrable_map_measure hmeas_abs
        (continuous_add_const _).measurable.aemeasurable).mpr ?_
      simpa [Function.comp_def] using
        ((integrable_maxCoord_add_iff m (stepVec y.1 j)).mpr hm').abs]
    calc ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf y.1 j = y),
          (a.1 j / hatAdv a y) * ∫ x, |maxCoord x| ∂(shiftMeasure m (stepVec y.1 j) : Meas K)
        ≤ ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf y.1 j = y),
          (a.1 j / hatAdv a y) * (∫ x, |maxCoord x| ∂(m : Meas K) + Real.sqrt K) := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
            (div_nonneg (a.2.nonneg j) hy.le)
          rw [integral_shiftMeasure (f := fun x : E K ↦ |maxCoord x|) m _
            (continuous_abs.comp (continuous_maxCoord K)).aestronglyMeasurable]
          calc ∫ x, |maxCoord (x + stepVec y.1 j)| ∂(m : Meas K)
              ≤ ∫ x, (|maxCoord x| + ‖stepVec y.1 j‖) ∂(m : Meas K) :=
                integral_mono (((integrable_maxCoord_add_iff m _).mpr hm').abs)
                  (hm.add (integrable_const _)) fun x ↦ by
                  have hsub := abs_maxCoord_sub_le (x + stepVec y.1 j) x
                  rw [add_sub_cancel_left] at hsub
                  linarith [abs_sub_abs_le_abs_sub (maxCoord (x + stepVec y.1 j)) (maxCoord x)]
            _ = ∫ x, |maxCoord x| ∂(m : Meas K) + ‖stepVec y.1 j‖ := by
                rw [integral_add hm (integrable_const _)]; simp
            _ ≤ ∫ x, |maxCoord x| ∂(m : Meas K) + Real.sqrt K := by
                gcongr; exact norm_stepVec_le y.1 j
      _ = ∫ x, |maxCoord x| ∂(m : Meas K) + Real.sqrt K := by
          rw [← Finset.sum_mul, sum_weights_sigSet hy, one_mul]

/-- Dynamic programming principle for the parabolically rescaled value function `rescaledValueFun`
for $0 < K$, $0 < T$, and $s \in (0, 1]$. -/
theorem rescaledValueFun_dpp {K T : ℕ} (hK : 0 < K) (hT : 0 < T) {s : ℝ}
    (hs : s ∈ Set.Ioc (0 : ℝ) 1)
    {m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))}
    (hm : Integrable (maxCoord (K := K)) (m : Measure (EuclideanSpace ℝ (Fin K)))) :
    rescaledValueFun T (s - 1 / (T : ℝ)) m =
      sInf (Set.range fun b : ForecasterDist K ↦
        sSup (Set.range fun a : AdvDist K ↦
          ∑ i : Fin K, b.1 i * hatAdv a (i, true) *
            rescaledValueFun T s (rescaledUpdate m a (i, true) T) +
          ∑ i : Fin K, b.1 i * hatAdv a (i, false) *
            rescaledValueFun T s (rescaledUpdate m a (i, false) T))) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hsqrt_ne : Real.sqrt T ≠ 0 := hsqrt_pos.ne'
  have hsT_pos : 0 < s * T := mul_pos hs.1 hT_pos
  have hsub_eq : (s - 1 / (T : ℝ)) * T = s * T - 1 := by field_simp
  let t : ℕ := Nat.ceil ((s - 1 / (T : ℝ)) * T)
  have ht_succ : t + 1 = Nat.ceil (s * T) := by
    dsimp only [t]; rw [hsub_eq]; exact ceil_sub_one_add_one hsT_pos
  have ht_lt : t < T := by
    have hceil_le : Nat.ceil (s * T) ≤ T := Nat.ceil_le.mpr (by nlinarith [hs.2])
    omega
  have hm_scale : Integrable (maxCoord (K := K)) (scaleMeasure m (Real.sqrt T) : Meas K) := by
    rw [toMeasure_scaleMeasure]
    refine (integrable_map_measure (continuous_maxCoord K).aestronglyMeasurable
      (continuous_const_smul _).measurable.aemeasurable).mpr ?_
    simp_rw [Function.comp_def, maxCoord_smul_nonneg _ hsqrt_pos.le]
    exact hm.const_mul _
  have hres_eq : ∀ a y, valueGame T (t + 1) (updateBelief (scaleMeasure m (Real.sqrt T)) a y) =
      Real.sqrt T * rescaledValueFun T s (rescaledUpdate m a y T) := fun a y ↦ by
    rw [rescaledValueFun_def, rescaledUpdate_def, scaleMeasure_mul, mul_inv_cancel₀ hsqrt_ne,
      scaleMeasure_one, ← ht_succ, ← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]
  let obj : ForecasterDist K → AdvDist K → ℝ := fun b a ↦
    ∑ i : Fin K, b.1 i * hatAdv a (i, true) *
      rescaledValueFun T s (rescaledUpdate m a (i, true) T) +
    ∑ i : Fin K, b.1 i * hatAdv a (i, false) *
      rescaledValueFun T s (rescaledUpdate m a (i, false) T)
  have hobj_bound : ∃ M : ℝ, ∀ b a, |obj b a| ≤ M := by
    let M₁ : ℝ := (Real.sqrt T)⁻¹ *
      ((∫ x, |maxCoord x| ∂(scaleMeasure m (Real.sqrt T) : Meas K)) + Real.sqrt K +
        (T : ℝ) * Real.sqrt K)
    refine ⟨M₁, fun b a ↦ ?_⟩
    have hval_bd : ∀ y : Signal K,
        |rescaledValueFun T s (rescaledUpdate m a y T)| ≤ M₁ := fun y ↦ by
      rw [show rescaledValueFun T s (rescaledUpdate m a y T) =
        (Real.sqrt T)⁻¹ * valueGame T (t + 1)
          (updateBelief (scaleMeasure m (Real.sqrt T)) a y) by
            rw [hres_eq, ← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul]]
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hsqrt_pos.le)
      have hsub := abs_valueFun_sub_le hK (T - (t + 1))
        (updateBelief (scaleMeasure m (Real.sqrt T)) a y)
        (integrable_maxCoord_updateBelief hm_scale a y)
      have hint_abs := abs_integral_maxCoord_updateBelief_le (scaleMeasure m (Real.sqrt T))
        hm_scale.abs a y
      have htri := abs_sub_le
        (valueGame T (t + 1) (updateBelief (scaleMeasure m (Real.sqrt T)) a y))
        (∫ x, maxCoord x ∂(updateBelief (scaleMeasure m (Real.sqrt T)) a y : Meas K)) 0
      simp only [sub_zero] at htri
      have hint_up : |∫ x, maxCoord x ∂(updateBelief (scaleMeasure m (Real.sqrt T)) a y : Meas K)| ≤
          ∫ x, |maxCoord x| ∂(updateBelief (scaleMeasure m (Real.sqrt T)) a y : Meas K) := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (maxCoord (K := K))
      have hle_T : ((T - (t + 1) : ℕ) : ℝ) ≤ T := by exact_mod_cast Nat.sub_le T (t + 1)
      have hmul_T : ((T - (t + 1) : ℕ) : ℝ) * Real.sqrt K ≤ (T : ℝ) * Real.sqrt K :=
        mul_le_mul_of_nonneg_right hle_T (Real.sqrt_nonneg _)
      change |valueFun (T - (t + 1)) (updateBelief (scaleMeasure m (Real.sqrt T)) a y)| ≤
        ∫ (x : EuclideanSpace ℝ (Fin K)), |maxCoord x| ∂↑(scaleMeasure m (Real.sqrt T)) +
          Real.sqrt K + (T : ℝ) * Real.sqrt K
      change |valueFun (T - (t + 1)) (updateBelief (scaleMeasure m (Real.sqrt T)) a y)| ≤
        |valueFun (T - (t + 1)) (updateBelief (scaleMeasure m (Real.sqrt T)) a y) -
          ∫ (x : EuclideanSpace ℝ (Fin K)), maxCoord x
            ∂↑(updateBelief (scaleMeasure m (Real.sqrt T)) a y)| +
        |∫ (x : EuclideanSpace ℝ (Fin K)), maxCoord x
          ∂↑(updateBelief (scaleMeasure m (Real.sqrt T)) a y)| at htri
      linarith
    have hsum1 : ∑ i : Fin K, b.1 i * hatAdv a (i, true) +
        ∑ i : Fin K, b.1 i * hatAdv a (i, false) = 1 := by
      rw [← Finset.sum_add_distrib]
      simp_rw [← mul_add, hatAdv_true_add_false, mul_one, b.2.sum_eq_one]
    calc |obj b a| ≤ (∑ i : Fin K, |b.1 i * hatAdv a (i, true) *
            rescaledValueFun T s (rescaledUpdate m a (i, true) T)|) +
          ∑ i : Fin K, |b.1 i * hatAdv a (i, false) *
            rescaledValueFun T s (rescaledUpdate m a (i, false) T)| :=
          (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _)
            (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ (∑ i : Fin K, b.1 i * hatAdv a (i, true) * M₁) +
            ∑ i : Fin K, b.1 i * hatAdv a (i, false) * M₁ := by
          refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) (Finset.sum_le_sum fun i _ ↦ ?_)
          · rw [abs_mul, abs_of_nonneg (mul_nonneg (b.2.nonneg i) (hatAdv_nonneg a (i, true)))]
            exact mul_le_mul_of_nonneg_left (hval_bd _)
              (mul_nonneg (b.2.nonneg i) (hatAdv_nonneg a (i, true)))
          · rw [abs_mul, abs_of_nonneg (mul_nonneg (b.2.nonneg i) (hatAdv_nonneg a (i, false)))]
            exact mul_le_mul_of_nonneg_left (hval_bd _)
              (mul_nonneg (b.2.nonneg i) (hatAdv_nonneg a (i, false)))
      _ = M₁ := by
          simp_rw [← Finset.sum_mul]
          rw [← add_mul, hsum1, one_mul]
  obtain ⟨M, hM⟩ := hobj_bound
  have _ : Nonempty (ForecasterDist K) := ⟨diracForecaster ⟨0, hK⟩⟩
  have hbdd_a : ∀ b, BddAbove (Set.range fun a ↦ Real.sqrt T * obj b a) := fun b ↦
    ⟨Real.sqrt T * M, by
      rintro _ ⟨a, rfl⟩
      exact mul_le_mul_of_nonneg_left ((abs_le.mp (hM b a)).2) hsqrt_pos.le⟩
  have hbdd_b : BddBelow (Set.range fun b ↦ sSup (Set.range fun a ↦ Real.sqrt T * obj b a)) :=
    ⟨-(Real.sqrt T * M), by
      rintro _ ⟨b, rfl⟩
      refine le_trans ?_ (le_csSup (hbdd_a b) ⟨diracAdv ∅, rfl⟩)
      have h1 := (abs_le.mp (hM b (diracAdv ∅))).1
      nlinarith⟩
  rw [rescaledValueFun_def]
  change (Real.sqrt T)⁻¹ * valueGame T t (scaleMeasure m (Real.sqrt T)) =
    sInf (Set.range fun b ↦ sSup (Set.range fun a ↦ obj b a))
  rw [valueGame_dpp hK ht_lt hm_scale]
  have hrw : (fun b : ForecasterDist K ↦ sSup (Set.range fun a : AdvDist K ↦
      ∑ i : Fin K, b.1 i * hatAdv a (i, true) *
        valueGame T (t + 1) (updateBelief (scaleMeasure m (Real.sqrt T)) a (i, true)) +
      ∑ i : Fin K, b.1 i * hatAdv a (i, false) *
        valueGame T (t + 1) (updateBelief (scaleMeasure m (Real.sqrt T)) a (i, false)))) =
      fun b ↦ sSup (Set.range fun a ↦ Real.sqrt T * obj b a) := funext fun b ↦
    congrArg sSup (congrArg Set.range (funext fun a ↦ by
      simp_rw [hres_eq]; dsimp only [obj]
      simp_rw [← mul_assoc, mul_comm (b.1 _ * hatAdv a _) (Real.sqrt T), mul_assoc,
        ← Finset.mul_sum, ← mul_add]))
  rw [hrw, mul_sInf_range_eq (inv_pos.mpr hsqrt_pos) hbdd_b]
  have hfn : (fun x : ForecasterDist K ↦
      (Real.sqrt T)⁻¹ * sSup (Set.range fun a ↦ Real.sqrt T * obj x a)) =
      fun b ↦ sSup (Set.range fun a ↦ obj b a) := funext fun b ↦ by
    rw [mul_sSup_range_eq (inv_pos.mpr hsqrt_pos) (hbdd_a b)]
    exact congrArg sSup (congrArg Set.range (funext fun a ↦ by simp [hsqrt_ne]))
  rw [hfn]

/-- Translation commutes with `rescaledUpdate` whenever $0 < T$ and $\hat{a}(y) \ne 0$. -/
lemma rescaledUpdate_shift {K T : ℕ} (hT : 0 < T)
    (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    {a : AdvDist K} {y : Signal K} (hy : hatAdv a y ≠ 0) (v : EuclideanSpace ℝ (Fin K)) :
    rescaledUpdate (shiftMeasure m v) a y T = shiftMeasure (rescaledUpdate m a y T) v := by
  have hsqrt : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)).ne'
  rw [rescaledUpdate_def, rescaledUpdate_def, scaleMeasure_shiftMeasure,
    ← shiftMeasure_updateBelief _ hy, scaleMeasure_shiftMeasure, smul_smul, inv_mul_cancel₀ hsqrt,
    one_smul]

private def reanchorAdv' {K n : ℕ} (m₀ : Prob K) (α : AdvStrategy K n) : AdvStrategy K n :=
  fun s ↦ ⟨fun h ↦ (α s).1 (m₀, h.2), (α s).2.comp (measurable_const.prodMk measurable_snd)⟩

private def reanchorForecaster' {K n : ℕ} (m₀ : Prob K) (β : ForecasterStrategy K n) :
    ForecasterStrategy K n :=
  fun s ↦ ⟨fun h ↦ (β s).1 (m₀, h.2), (β s).2.comp (measurable_const.prodMk measurable_snd)⟩

private lemma pathHistory_fst {K n : ℕ} (m : Prob K) (α : AdvStrategy K n)
    (p : Fin n → Fin K × Finset (Fin K)) (s : ℕ) (hs : s ≤ n) :
    (pathHistory m α p s hs).1 = m := by
  cases s <;> rfl

private lemma pathHistory_snd_succ {K n : ℕ} (m : Prob K) (α : AdvStrategy K n)
    (p : Fin n → Fin K × Finset (Fin K)) (s : ℕ) (hs : s + 1 ≤ n) :
    (pathHistory m α p (s + 1) hs).2 =
      Fin.snoc (pathHistory m α p s (Nat.le_of_succ_le hs)).2
        ((α ⟨s, hs⟩).1 (pathHistory m α p s (Nat.le_of_succ_le hs)),
          signalOf (p ⟨s, hs⟩).1 (p ⟨s, hs⟩).2) := rfl

private lemma pathWeight_reanchor {K n : ℕ} (m₁ m₂ : Prob K) (α : AdvStrategy K n)
    (β : ForecasterStrategy K n) (p : Fin n → Fin K × Finset (Fin K)) :
    pathWeight m₁ (reanchorAdv' m₂ α) (reanchorForecaster' m₂ β) p = pathWeight m₂ α β p := by
  rw [pathWeight_def, pathWeight_def]
  have hhist : ∀ (s : ℕ) (hs : s ≤ n),
      (pathHistory m₁ (reanchorAdv' m₂ α) p s hs).2 = (pathHistory m₂ α p s hs).2 :=
    fun s hs ↦ by
      induction s with
      | zero => rfl
      | succ s ih =>
          have ih' := ih (Nat.le_of_succ_le hs)
          have hfst := pathHistory_fst m₂ α p s (Nat.le_of_succ_le hs)
          have hpair : (m₂, (pathHistory m₁ (reanchorAdv' m₂ α) p s (Nat.le_of_succ_le hs)).2) =
              pathHistory m₂ α p s (Nat.le_of_succ_le hs) :=
            Prod.ext hfst.symm ih'
          rw [pathHistory_snd_succ, pathHistory_snd_succ]
          dsimp only [reanchorAdv']
          rw [hpair]
          exact congrArg (fun x ↦ Fin.snoc x _) ih'
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  have h2 := hhist s.1 s.isLt.le
  have hfst := pathHistory_fst m₂ α p s.1 s.isLt.le
  have heq : (m₂, (pathHistory m₁ (reanchorAdv' m₂ α) p s.1 s.isLt.le).2) =
      pathHistory m₂ α p s.1 s.isLt.le :=
    Prod.ext hfst.symm h2
  dsimp only [reanchorAdv', reanchorForecaster']
  rw [heq]

/-- Translation equivariance of `valueFun` in the direction $\mathbf{1} \in \mathbb{R}^K$. -/
theorem valueFun_shift {K : ℕ} (hK : 0 < K) (n : ℕ)
    {m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))}
    (hm : Integrable (maxCoord (K := K)) (m : Measure (EuclideanSpace ℝ (Fin K)))) (c : ℝ) :
    valueFun n (shiftMeasure m (c • onesVec K)) = valueFun n m + c := by
  have hreg : ∀ (m₀ : Prob K) (hm₀ : Integrable (maxCoord (K := K)) (m₀ : Meas K)) (d : ℝ)
      (α : AdvStrategy K n) (β : ForecasterStrategy K n),
      regret n (shiftMeasure m₀ (d • onesVec K)) (reanchorAdv' m₀ α) (reanchorForecaster' m₀ β) =
        regret n m₀ α β + d := fun m₀ hm₀ d α β ↦ by
    rw [regret_eq_sum_pathWeight n _ ((integrable_maxCoord_shiftMeasure_iff m₀ _).mpr hm₀),
      regret_eq_sum_pathWeight n m₀ hm₀]
    have hsum_c : ∑ p : Fin n → Fin K × Finset (Fin K), pathWeight m₀ α β p * d = d := by
      rw [← Finset.sum_mul, sum_pathWeight_eq_one, one_mul]
    calc ∑ p, pathWeight (shiftMeasure m₀ (d • onesVec K)) (reanchorAdv' m₀ α)
            (reanchorForecaster' m₀ β) p *
          ∫ x, maxCoord (x + pathShift p) ∂(shiftMeasure m₀ (d • onesVec K) : Meas K)
        = ∑ p, pathWeight m₀ α β p * ((∫ x, maxCoord (x + pathShift p) ∂(m₀ : Meas K)) + d) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [pathWeight_reanchor]; congr 1
          rw [integral_shiftMeasure (f := fun x : E K ↦ maxCoord (x + pathShift p)) _ _
            ((continuous_maxCoord K).comp (continuous_add_const _)).aestronglyMeasurable]
          have hint : Integrable (fun x ↦ maxCoord (x + pathShift p)) (m₀ : Meas K) :=
            (integrable_maxCoord_add_iff m₀ (pathShift p)).mpr hm₀
          have heq : (fun x : E K ↦ maxCoord (x + d • onesVec K + pathShift p)) =
              fun x ↦ maxCoord (x + pathShift p) + d := funext fun x ↦ by
            rw [add_right_comm, maxCoord_add_smul_onesVec hK]
          rw [heq, integral_add hint (integrable_const _)]
          simp
      _ = (∑ p, pathWeight m₀ α β p * ∫ x, maxCoord (x + pathShift p) ∂(m₀ : Meas K)) + d := by
          simp_rw [mul_add, Finset.sum_add_distrib, hsum_c]
  have hle : ∀ (m₀ : Prob K) (hm₀ : Integrable (maxCoord (K := K)) (m₀ : Meas K)) (d : ℝ),
      valueFun n (shiftMeasure m₀ (d • onesVec K)) ≤ valueFun n m₀ + d := fun m₀ hm₀ d ↦ by
    let m₁ := shiftMeasure m₀ (d • onesVec K)
    have hm₁ : Integrable (maxCoord (K := K)) (m₁ : Meas K) :=
      (integrable_maxCoord_shiftMeasure_iff m₀ _).mpr hm₀
    have hshift_back : shiftMeasure m₁ ((-d) • onesVec K) = m₀ := by
      rw [shiftMeasure_shiftMeasure, ← add_smul, add_neg_cancel, zero_smul, shiftMeasure_zero]
    have hbound : ∀ β : ForecasterStrategy K n,
        valueFun n m₁ ≤ sSup (Set.range fun α : AdvStrategy K n ↦ regret n m₀ α β) + d :=
      fun β ↦ by
        have hinf : valueFun n m₁ ≤
            sSup (Set.range fun α' : AdvStrategy K n ↦
              regret n m₁ α' (reanchorForecaster' m₀ β)) :=
          csInf_le (bddBelow_sup_regret n m₁ hm₁) ⟨reanchorForecaster' m₀ β, rfl⟩
        refine hinf.trans (csSup_le ⟨_, ⟨reanchorAdv' m₀ (fun _ ↦ ⟨fun _ ↦ diracAdv ∅,
          measurable_const⟩), rfl⟩⟩ ?_)
        rintro _ ⟨α', rfl⟩
        have hreg1 := hreg m₁ hm₁ (-d) α' (reanchorForecaster' m₀ β)
        rw [hshift_back] at hreg1
        have heq_f : regret n m₀ (reanchorAdv' m₁ α') (reanchorForecaster' m₁
            (reanchorForecaster' m₀ β)) =
            regret n m₀ (reanchorAdv' m₁ α') β := by
          rw [regret_eq_sum_pathWeight n m₀ hm₀, regret_eq_sum_pathWeight n m₀ hm₀]
          exact Finset.sum_congr rfl fun p _ ↦ by
            congr 1; rw [pathWeight_def, pathWeight_def]
            refine Finset.prod_congr rfl fun s _ ↦ ?_
            have hfst := pathHistory_fst m₀ (reanchorAdv' m₁ α') p s.1 s.isLt.le
            have hpair : (m₀, (pathHistory m₀ (reanchorAdv' m₁ α') p s.1 s.isLt.le).2) =
                pathHistory m₀ (reanchorAdv' m₁ α') p s.1 s.isLt.le :=
              Prod.ext hfst.symm rfl
            dsimp only [reanchorForecaster']; rw [hpair]
        have hsup := le_csSup (bddAbove_regret n m₀ hm₀ β) ⟨reanchorAdv' m₁ α', rfl⟩
        linarith
    have hle_sub : valueFun n m₁ - d ≤ valueFun n m₀ := by
      refine le_csInf ⟨_, ⟨fun _ ↦ ⟨fun _ ↦ diracForecaster ⟨0, hK⟩, measurable_const⟩, rfl⟩⟩ ?_
      rintro _ ⟨β, rfl⟩
      linarith [hbound β]
    linarith
  apply le_antisymm (hle m hm c)
  have hm' : Integrable (maxCoord (K := K)) (shiftMeasure m (c • onesVec K) : Meas K) :=
    (integrable_maxCoord_shiftMeasure_iff m _).mpr hm
  have hback := hle (shiftMeasure m (c • onesVec K)) hm' (-c)
  rw [shiftMeasure_shiftMeasure, ← add_smul, add_neg_cancel, zero_smul, shiftMeasure_zero] at hback
  linarith

/-- Translation equivariance of `rescaledValueFun` in the direction $\mathbf{1} \in \mathbb{R}^K$.
-/
theorem rescaledValueFun_shift {K T : ℕ} (hK : 0 < K) (hT : 0 < T) (s : ℝ)
    {m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))}
    (hm : Integrable (maxCoord (K := K)) (m : Measure (EuclideanSpace ℝ (Fin K)))) (c : ℝ) :
    rescaledValueFun T s (shiftMeasure m (c • onesVec K)) = rescaledValueFun T s m + c := by
  have hsqrt : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)).ne'
  have hm_scale : Integrable (maxCoord (K := K)) (scaleMeasure m (Real.sqrt T) : Meas K) := by
    rw [toMeasure_scaleMeasure]
    refine (integrable_map_measure (continuous_maxCoord K).aestronglyMeasurable
      (continuous_const_smul _).measurable.aemeasurable).mpr ?_
    simp_rw [Function.comp_def, maxCoord_smul_nonneg _ (Real.sqrt_nonneg _)]
    exact hm.const_mul _
  rw [rescaledValueFun_def, rescaledValueFun_def, scaleMeasure_shiftMeasure, smul_smul]
  change (Real.sqrt T)⁻¹ * valueFun (T - ⌈s * (T : ℝ)⌉₊)
      (shiftMeasure (scaleMeasure m (Real.sqrt T)) ((Real.sqrt T * c) • onesVec K)) =
    (Real.sqrt T)⁻¹ * valueFun (T - ⌈s * (T : ℝ)⌉₊) (scaleMeasure m (Real.sqrt T)) + c
  rw [valueFun_shift hK _ hm_scale (Real.sqrt T * c), mul_add,
    ← mul_assoc, inv_mul_cancel₀ hsqrt, one_mul]

end RescalingAndDPP

end Papers.arxiv_2209_01256
