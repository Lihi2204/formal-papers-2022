module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Fečkan, Marko Kostić, Daniel
   Velinov, "$(\omega,{\rho})$-Periodic solutions of abstract integro-differential impulsive
   equations on Banach space", arXiv:2203.05110, https://arxiv.org/abs/2203.05110. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05110.GreenEstimates
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Green's Integral Operator on $\mathcal{PC}([0, \omega] : X)$ and Piecewise Equicontinuity

This module constructs Green's integral-plus-impulse operator $R_0$ on the Banach space
$\Psi = \mathcal{PC}([0, \omega] : X)$ and proves its piecewise continuity, uniform norm bound,
and piecewise equicontinuity needed for Schauder's fixed-point theorem in Section 3:
- `greenOpApply`, `pieceKernelOp`, `pieceImpulseOp`: pointwise definition of $R_0(h)$ and its
  continuous subinterval extensions on each closed piece $[G.\mathrm{node}_k,
  G.\mathrm{node}_{k+1}]$.
- `greenOpPiecewise`, `greenOpPiecewise_apply_of_mem`, `greenOpPiecewise_pieceExt_eq`: packaging
  $R_0(h)$ as an element of `PiecewiseContOn G X`.
- `norm_greenOpPiecewise_le`: uniform supremum-norm bound
  $\|R_0(h)\| \le K \cdot C_2 + C_1$ for forcings bounded by $K$.
- `continuous_realOperator_of_finiteDimensional` and
  `equicontinuous_greenOpPiecewise_toPieceCont`: operator-norm continuity of $C_0$-semigroups in
  finite dimensions and piecewise equicontinuity of $\{R_0(H_j)\}$ on each subinterval.

## Main declarations

- `Papers.arxiv_2203_05110.greenOpApply`,
  `Papers.arxiv_2203_05110.pieceKernelOp`,
  `Papers.arxiv_2203_05110.pieceImpulseOp`: Green's operator and subinterval extensions.
- `Papers.arxiv_2203_05110.greenOpPiecewise`,
  `Papers.arxiv_2203_05110.greenOpPiecewise_apply_of_mem`,
  `Papers.arxiv_2203_05110.greenOpPiecewise_pieceExt_eq`: `PiecewiseContOn` packaging.
- `Papers.arxiv_2203_05110.norm_greenOpPiecewise_le`: uniform operator bound.
- `Papers.arxiv_2203_05110.continuous_realOperator_of_finiteDimensional`,
  `Papers.arxiv_2203_05110.equicontinuous_greenOpPiecewise_toPieceCont`: piecewise
  equicontinuity on $\mathcal{PC}([0, \omega] : X)$.

## Source correspondence

- `main.tex` (`arXiv:2203.05110`), Section 3 (Theorem 3.2, Step 3,
  lines 666–708).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators NNReal

namespace Papers.arxiv_2203_05110

/-! ### Green's Integral Operator on $\mathcal{PC}([0, \omega] : X)$ and Equicontinuity -/

section GreenOperator

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Green's integral-plus-impulse operator $R_0(h)$ mapping a forcing $h : \mathbb{R} \to X$
to the $(\omega, \rho)$-periodic mild variation-of-constants expression on $[0, \omega]$:
$$(R_0 h)(t) = \int_0^\omega H(t, \tau) h(\tau)\, d\tau + \sum_{i=1}^m H(t, \tau_i) d_i.$$ -/
@[expose] def greenOpApply (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X)
    (d : Fin G.numImpulses → X) (h : ℝ → X) (t : ℝ) : X :=
  (∫ τ in (0 : ℝ)..G.omega, greenKernel G S B Rinv t τ (h τ)) +
    ∑ i : Fin G.numImpulses, greenKernel G S B Rinv t (G.tau i) (d i)

/-- Continuous extension of `greenKernel G S B Rinv t τ` on the `k`-th subinterval
`[G.node k.castSucc, G.node k.succ]`, obtained by freezing the step predicates `G.tau i < t`
and `t ≤ G.tau i` at `G.tau i ≤ G.node k.castSucc` and `G.node k.castSucc < G.tau i`. -/
def pieceKernelOp (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X)
    (k : Fin (G.numImpulses + 1)) (t τ : ℝ) : X →L[ℝ] X :=
  let a := G.node k.castSucc
  if τ < t then
    ((S.realOperator t).comp ((impulseProd G B (fun i ↦ G.tau i ≤ a)).comp
      (Rinv.comp ((S.realOperator (G.omega - t)).comp
        (impulseProd G B (fun i ↦ a < G.tau i))))) + ContinuousLinearMap.id ℝ X).comp
      ((S.realOperator (t - τ)).comp
        (impulseProd G B (fun i ↦ τ < G.tau i ∧ G.tau i ≤ a)))
  else
    (S.realOperator t).comp ((impulseProd G B (fun i ↦ G.tau i ≤ a)).comp
      (Rinv.comp ((S.realOperator (G.omega - τ)).comp
        (impulseProd G B (fun i ↦ τ < G.tau i)))))

private lemma tau_lt_iff_tau_le_node (G : ImpulsiveGrid) (k : Fin (G.numImpulses + 1))
    {t : ℝ} (ht : t ∈ G.pieceSet k) (i : Fin G.numImpulses) :
    G.tau i < t ↔ G.tau i ≤ G.node k.castSucc := by
  by_cases hk : k = 0
  · subst hk; rw [G.pieceSet_zero, G.node_zero] at ht; simp only [Fin.castSucc_zero, G.node_zero]
    exact ⟨fun hlt ↦ absurd ⟨G.tau_pos i, hlt.trans_le ht.2⟩ (G.not_tau_mem_Ioo_node 0 i),
      fun hle ↦ absurd hle (not_le_of_gt (G.tau_pos i))⟩
  · rw [G.pieceSet_of_ne_zero hk] at ht
    refine ⟨fun hlt ↦ ?_, fun hle ↦ hle.trans_lt ht.1⟩
    by_contra hgt; push Not at hgt; exact G.not_tau_mem_Ioo_node k i ⟨hgt, hlt.trans_le ht.2⟩

/-- On `G.pieceSet k`, `pieceKernelOp` agrees identically with `greenKernel`. -/
lemma pieceKernelOp_eq_greenKernel (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X)
    (k : Fin (G.numImpulses + 1)) {t : ℝ} (ht : t ∈ G.pieceSet k) (τ : ℝ) :
    pieceKernelOp G S B Rinv k t τ = greenKernel G S B Rinv t τ := by
  have hp₁ : (fun i ↦ G.tau i ≤ G.node k.castSucc) = fun i ↦ G.tau i < t :=
    funext fun i ↦ propext (tau_lt_iff_tau_le_node G k ht i).symm
  have hp₂ : (fun i ↦ G.node k.castSucc < G.tau i) = fun i ↦ t ≤ G.tau i :=
    funext fun i ↦ propext
      ⟨fun hgt ↦ not_lt.mp fun hlt ↦ not_le_of_gt hgt ((tau_lt_iff_tau_le_node G k ht i).mp hlt),
       fun hle ↦ not_le.mp fun hlen ↦ not_lt_of_ge hle ((tau_lt_iff_tau_le_node G k ht i).mpr hlen)⟩
  have hp₃ : (fun i ↦ τ < G.tau i ∧ G.tau i ≤ G.node k.castSucc) =
      fun i ↦ τ < G.tau i ∧ G.tau i < t :=
    funext fun i ↦ propext (and_congr_right fun _ ↦ (tau_lt_iff_tau_le_node G k ht i).symm)
  rw [greenKernel_def]; simp only [pieceKernelOp, hp₁, hp₂, hp₃]

/-- Continuous extension of `greenKernel G S B Rinv t (G.tau i)` on the closed `k`-th subinterval
`[G.node k.castSucc, G.node k.succ]`, freezing `G.tau i < t` to `G.tau i ≤ G.node k.castSucc`. -/
def pieceImpulseOp (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X)
    (k : Fin (G.numImpulses + 1)) (t : ℝ) (i : Fin G.numImpulses) : X →L[ℝ] X :=
  let a := G.node k.castSucc
  if G.tau i ≤ a then
    ((S.realOperator t).comp ((impulseProd G B (fun j ↦ G.tau j ≤ a)).comp
      (Rinv.comp ((S.realOperator (G.omega - t)).comp
        (impulseProd G B (fun j ↦ a < G.tau j))))) + ContinuousLinearMap.id ℝ X).comp
      ((S.realOperator (t - G.tau i)).comp
        (impulseProd G B (fun j ↦ G.tau i < G.tau j ∧ G.tau j ≤ a)))
  else
    (S.realOperator t).comp ((impulseProd G B (fun j ↦ G.tau j ≤ a)).comp
      (Rinv.comp ((S.realOperator (G.omega - G.tau i)).comp
        (impulseProd G B (fun j ↦ G.tau i < G.tau j)))))

/-- On `G.pieceSet k`, `pieceImpulseOp` agrees identically with `greenKernel` at `G.tau i`. -/
lemma pieceImpulseOp_eq_greenKernel (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X)
    (k : Fin (G.numImpulses + 1)) {t : ℝ} (ht : t ∈ G.pieceSet k) (i : Fin G.numImpulses) :
    pieceImpulseOp G S B Rinv k t i = greenKernel G S B Rinv t (G.tau i) := by
  rw [← pieceKernelOp_eq_greenKernel G S B Rinv k ht (G.tau i)]
  simp only [pieceImpulseOp, pieceKernelOp, tau_lt_iff_tau_le_node G k ht i]

/-- Uniform operator-norm bound on `pieceKernelOp` across `Icc (G.node k.castSucc) (G.node k.succ)`
and `Icc 0 G.omega`. -/
lemma norm_pieceKernelOp_le (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X)
    {M γ : ℝ} (hS : S.HasGrowthBound γ M)
    (k : Fin (G.numImpulses + 1))
    {t : ℝ} (ht : t ∈ Icc (G.node k.castSucc) (G.node k.succ))
    {τ : ℝ} (hτ : τ ∈ Icc 0 G.omega) :
    ‖pieceKernelOp G S B Rinv k t τ‖ ≤
      (M ^ 2 * (impulseProdBound G B) ^ 2 * ‖Rinv‖ * (max (Real.exp (γ * G.omega)) 1) ^ 2 + 1) *
        (M * impulseProdBound G B * max (Real.exp (γ * G.omega)) 1) := by
  have hM : 0 ≤ M := zero_le_one.trans hS.one_le
  let P := impulseProdBound G B; have hP1 := one_le_impulseProdBound G B
  have hP := impulseProdBound_nonneg G B
  let E := max (Real.exp (γ * G.omega)) 1; have hE1 : 1 ≤ E := le_max_right _ _
  have hE : 0 ≤ E := zero_le_one.trans hE1
  have ht0 : 0 ≤ t := (G.node_mem_Icc k.castSucc).1.trans ht.1
  have htω : t ≤ G.omega := ht.2.trans (G.node_mem_Icc k.succ).2
  have hSt : ∀ (s : ℝ), 0 ≤ s → s ≤ G.omega → ‖S.realOperator s‖ ≤ M * E := fun s hs0 hsω ↦
    (hS.bound s hs0).trans (mul_le_mul_of_nonneg_left (exp_mul_le_max hs0 hsω) hM)
  dsimp only [pieceKernelOp]
  split_ifs with hτt
  · have hleft :
        ‖(S.realOperator t).comp ((impulseProd G B (fun i ↦ G.tau i ≤ G.node k.castSucc)).comp
          (Rinv.comp ((S.realOperator (G.omega - t)).comp
            (impulseProd G B (fun i ↦ G.node k.castSucc < G.tau i))))) +
          ContinuousLinearMap.id ℝ X‖ ≤ M ^ 2 * P ^ 2 * ‖Rinv‖ * E ^ 2 + 1 :=
      (norm_add_le _ _).trans (add_le_add ((opNorm_comp5_bound (hSt t ht0 htω)
        (norm_impulseProd_le G B (fun i ↦ G.tau i ≤ G.node k.castSucc)) (le_refl ‖Rinv‖)
        (hSt (G.omega - t) (sub_nonneg.mpr htω) (by linarith))
        (norm_impulseProd_le G B (fun i ↦ G.node k.castSucc < G.tau i))).trans_eq (by ring))
        ContinuousLinearMap.norm_id_le)
    exact opNorm_comp2_bound hleft ((opNorm_comp2_bound
      (hSt (t - τ) (sub_nonneg.mpr hτt.le) (by linarith [hτ.1]))
      (norm_impulseProd_le G B (fun i ↦ τ < G.tau i ∧ G.tau i ≤ G.node k.castSucc))).trans_eq
      (by ring))
  · push Not at hτt
    have hMPE1 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hS.one_le hP1) hE1
    have hbase := (opNorm_comp5_bound (hSt t ht0 htω)
      (norm_impulseProd_le G B (fun i ↦ G.tau i ≤ G.node k.castSucc)) (le_refl ‖Rinv‖)
      (hSt (G.omega - τ) (sub_nonneg.mpr hτ.2) (by linarith [hτ.1]))
      (norm_impulseProd_le G B (fun i ↦ τ < G.tau i))).trans_eq
      (show M * E * P * ‖Rinv‖ * (M * E) * P = M ^ 2 * P ^ 2 * ‖Rinv‖ * E ^ 2 by ring)
    have hstep1 : M ^ 2 * P ^ 2 * ‖Rinv‖ * E ^ 2 ≤ (M ^ 2 * P ^ 2 * ‖Rinv‖ * E ^ 2 + 1) * 1 := by
      linarith
    exact hbase.trans (hstep1.trans (mul_le_mul_of_nonneg_left hMPE1 (by positivity)))

private lemma continuous_realOperator_uncurry [CompleteSpace X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) :
    Continuous (fun p : ℝ × X ↦ S.realOperator p.1 p.2) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    S.tendsto_realOperator_apply continuous_fst.continuousAt continuous_snd.continuousAt

private lemma aestronglyMeasurable_impulseProd_apply (G : ImpulsiveGrid)
    (B : Fin G.numImpulses → X →L[ℂ] X) {μ : Measure ℝ}
    {P : ℝ → Fin G.numImpulses → Prop} [∀ τ, DecidablePred (P τ)]
    (hP : ∀ i : Fin G.numImpulses, MeasurableSet {τ : ℝ | P τ i})
    {h : ℝ → X} (hh : AEStronglyMeasurable h μ) :
    AEStronglyMeasurable (fun τ ↦ impulseProd G B (P τ) (h τ)) μ := by
  have hfold : ∀ (l : List (Fin G.numImpulses)) (acc : ℝ → X →L[ℝ] X),
      (∀ {v : ℝ → X}, AEStronglyMeasurable v μ → AEStronglyMeasurable (fun τ ↦ acc τ (v τ)) μ) →
      ∀ {v : ℝ → X}, AEStronglyMeasurable v μ →
        AEStronglyMeasurable (fun τ ↦
          (l.foldl (fun a i ↦ if P τ i then
            a.comp (ContinuousLinearMap.id ℝ X + (B i).restrictScalars ℝ) else a)
            (acc τ)) (v τ)) μ := by
    intro l; induction l with
    | nil => intro acc hacc v hv; exact hacc hv
    | cons i t ih =>
      intro acc hacc v hv; simp only [List.foldl_cons]
      refine ih _ (fun {w} hw ↦ ?_) hv
      have hstep := (ContinuousLinearMap.id ℝ X + (B i).restrictScalars ℝ).continuous
      refine (((hacc (hstep.comp_aestronglyMeasurable hw)).mono_measure
        Measure.restrict_le_self).piecewise (hP i).nullMeasurableSet
        ((hacc hw).mono_measure Measure.restrict_le_self)).congr ?_
      filter_upwards with τ; by_cases hτ : P τ i <;> simp [Set.piecewise, hτ]
  refine (hfold (List.finRange G.numImpulses).reverse (fun _ ↦ ContinuousLinearMap.id ℝ X)
    (fun hv ↦ hv) hh).congr ?_
  filter_upwards with τ; rw [impulseProd_def]; congr 1
  have hfilter : ∀ (l : List (Fin G.numImpulses)) (acc : X →L[ℝ] X),
      l.foldl (fun a i ↦ if P τ i then
        a.comp (ContinuousLinearMap.id ℝ X + (B i).restrictScalars ℝ) else a) acc =
      (l.filter (fun i ↦ decide (P τ i))).foldl
        (fun a i ↦ a.comp (ContinuousLinearMap.id ℝ X + (B i).restrictScalars ℝ)) acc := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons i t ih =>
      intro acc; simp only [List.filter_cons, List.foldl_cons, decide_eq_true_eq]
      split_ifs <;> exact ih _
  exact hfilter _ _

private lemma aestronglyMeasurable_pieceKernelOp_apply [CompleteSpace X] (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X)
    (k : Fin (G.numImpulses + 1)) (t : ℝ)
    {h : ℝ → X} (hh : AEStronglyMeasurable h (volume.restrict (Icc 0 G.omega))) :
    AEStronglyMeasurable (fun τ ↦ pieceKernelOp G S B Rinv k t τ (h τ))
      (volume.restrict (Ioc 0 G.omega)) := by
  have hh_ioc := hh.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hjoint := continuous_realOperator_uncurry S
  let L₁ : X →L[ℝ] X :=
    (S.realOperator t).comp ((impulseProd G B (fun i ↦ G.tau i ≤ G.node k.castSucc)).comp
      (Rinv.comp ((S.realOperator (G.omega - t)).comp
        (impulseProd G B (fun i ↦ G.node k.castSucc < G.tau i))))) +
      ContinuousLinearMap.id ℝ X
  let L₂ : X →L[ℝ] X :=
    (S.realOperator t).comp (impulseProd G B (fun i ↦ G.tau i ≤ G.node k.castSucc))
  have hm1 := aestronglyMeasurable_impulseProd_apply G B
    (P := fun τ i ↦ τ < G.tau i ∧ G.tau i ≤ G.node k.castSucc)
    (fun i ↦ by
      by_cases h : G.tau i ≤ G.node k.castSucc
      · have : {τ : ℝ | τ < G.tau i ∧ G.tau i ≤ G.node k.castSucc} = Iio (G.tau i) := by
          ext τ; simp [h]
        rw [this]; exact measurableSet_Iio
      · have : {τ : ℝ | τ < G.tau i ∧ G.tau i ≤ G.node k.castSucc} = ∅ := by ext τ; simp [h]
        rw [this]; exact MeasurableSet.empty) hh_ioc
  have hm2 := aestronglyMeasurable_impulseProd_apply G B
    (P := fun τ i ↦ τ < G.tau i) (fun _ ↦ measurableSet_Iio) hh_ioc
  have hb1 : AEStronglyMeasurable (fun τ ↦ L₁ (S.realOperator (t - τ)
      (impulseProd G B (fun i ↦ τ < G.tau i ∧ G.tau i ≤ G.node k.castSucc) (h τ))))
      (volume.restrict (Ioc 0 G.omega)) :=
    L₁.continuous.comp_aestronglyMeasurable (hjoint.comp_aestronglyMeasurable
      ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk hm1))
  have hb2 : AEStronglyMeasurable (fun τ ↦ L₂ (Rinv (S.realOperator (G.omega - τ)
      (impulseProd G B (fun i ↦ τ < G.tau i) (h τ)))))
      (volume.restrict (Ioc 0 G.omega)) :=
    L₂.continuous.comp_aestronglyMeasurable (Rinv.continuous.comp_aestronglyMeasurable
      (hjoint.comp_aestronglyMeasurable
        ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk hm2)))
  refine ((hb1.mono_measure Measure.restrict_le_self).piecewise
    (measurableSet_Iio (a := t)).nullMeasurableSet
    (hb2.mono_measure Measure.restrict_le_self)).congr ?_
  filter_upwards with τ
  simp only [Set.piecewise, Set.mem_Iio, pieceKernelOp, L₁, L₂, ContinuousLinearMap.comp_apply]
  split_ifs <;> rfl

omit [NormedSpace ℂ X] in
private lemma nonneg_of_ae_norm_le (G : ImpulsiveGrid) {h : ℝ → X} {K : ℝ}
    (hh_bdd : ∀ᵐ τ ∂volume.restrict (Icc 0 G.omega), ‖h τ‖ ≤ K) : 0 ≤ K := by
  have hne : volume.restrict (Icc 0 G.omega) ≠ 0 := by
    rw [ne_eq, Measure.restrict_eq_zero, Real.volume_Icc, ENNReal.ofReal_eq_zero]
    linarith [G.omega_pos]
  have : NeZero (volume.restrict (Icc 0 G.omega)) := ⟨hne⟩
  obtain ⟨τ, hτ⟩ := hh_bdd.exists
  exact (norm_nonneg (h τ)).trans hτ

private lemma integral_le_piecewise_of_nonneg_ae {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    {f g₁ g₂ : ℝ → ℝ} (hf_int : IntervalIntegrable f volume a b)
    (hle₁ : ∀ᵐ x ∂volume.restrict (Ioc a c), f x ≤ g₁ x)
    (hle₂ : ∀ᵐ x ∂volume.restrict (Ioc c b), f x ≤ g₂ x)
    (hg₁ : IntervalIntegrable g₁ volume a c) (hg₂ : IntervalIntegrable g₂ volume c b) :
    (∫ x in a..b, f x) ≤ (∫ x in a..c, g₁ x) + ∫ x in c..b, g₂ x := by
  have h1 : IntervalIntegrable f volume a c :=
    hf_int.mono_set (by
      rw [uIcc_of_le hac, uIcc_of_le (hac.trans hcb)]; exact Icc_subset_Icc_right hcb)
  have h2 : IntervalIntegrable f volume c b :=
    hf_int.mono_set (by
      rw [uIcc_of_le hcb, uIcc_of_le (hac.trans hcb)]; exact Icc_subset_Icc_left hac)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    intervalIntegral.integral_of_le hac, intervalIntegral.integral_of_le hcb,
    intervalIntegral.integral_of_le hac, intervalIntegral.integral_of_le hcb]
  exact add_le_add
    (MeasureTheory.integral_mono_ae
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hac).mp h1)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hac).mp hg₁) hle₁)
    (MeasureTheory.integral_mono_ae
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcb).mp h2)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcb).mp hg₂) hle₂)

/-- Continuity of `t ↦ ∫_0^ω pieceKernelOp k t τ (h τ) dτ` on `[G.node k.castSucc, G.node k.succ]`
for any strongly measurable a.e.-bounded forcing `h`. -/
lemma continuousOn_integral_pieceKernelOp [CompleteSpace X] (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X)
    (k : Fin (G.numImpulses + 1))
    {h : ℝ → X} (hh_meas : AEStronglyMeasurable h (volume.restrict (Icc 0 G.omega)))
    {K : ℝ} (hh_bdd : ∀ᵐ τ ∂volume.restrict (Icc 0 G.omega), ‖h τ‖ ≤ K) :
    ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..G.omega, pieceKernelOp G S B Rinv k t τ (h τ))
      (Icc (G.node k.castSucc) (G.node k.succ)) := by
  obtain ⟨γ, M, hS⟩ := S.existsGrowthBound; have hM : 0 ≤ M := zero_le_one.trans hS.one_le
  let P := impulseProdBound G B; have hP := impulseProdBound_nonneg G B
  let E := max (Real.exp (γ * G.omega)) 1
  let C_op := (M ^ 2 * P ^ 2 * ‖Rinv‖ * E ^ 2 + 1) * (M * P * E)
  have hCop : 0 ≤ C_op := by positivity
  have hK : 0 ≤ K := nonneg_of_ae_norm_le G hh_bdd
  have hh_bdd_ioc : ∀ᵐ τ ∂volume.restrict (Ioc 0 G.omega), ‖h τ‖ ≤ K :=
    hh_bdd.filter_mono (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
  intro t₀ _; rw [ContinuousWithinAt]; simp_rw [intervalIntegral.integral_of_le G.omega_pos.le]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C_op * K)
    (Eventually.of_forall fun t ↦ aestronglyMeasurable_pieceKernelOp_apply G S B Rinv k t hh_meas)
    ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hh_bdd_ioc] with τ hτ hKτ
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (norm_pieceKernelOp_le G S B Rinv hS k ht (Ioc_subset_Icc_self hτ))
        hKτ (norm_nonneg _) hCop)
  · rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t₀)] with τ hτt₀ _
    rcases lt_or_gt_of_ne hτt₀ with hlt | hgt
    · have hev : ∀ᶠ t in 𝓝[Icc (G.node k.castSucc) (G.node k.succ)] t₀,
          pieceKernelOp G S B Rinv k t τ (h τ) =
            ((S.realOperator t).comp ((impulseProd G B (fun i ↦ G.tau i ≤ G.node k.castSucc)).comp
              (Rinv.comp ((S.realOperator (G.omega - t)).comp
                (impulseProd G B (fun i ↦ G.node k.castSucc < G.tau i))))) +
              ContinuousLinearMap.id ℝ X)
              (S.realOperator (t - τ)
                (impulseProd G B (fun i ↦ τ < G.tau i ∧ G.tau i ≤ G.node k.castSucc) (h τ))) := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt)] with t ht
        simp [pieceKernelOp, show τ < t from ht]
      simp only [pieceKernelOp, hlt, ↓reduceIte]
      refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
      let v₃ := impulseProd G B (fun i ↦ τ < G.tau i ∧ G.tau i ≤ G.node k.castSucc) (h τ)
      let Q₁ := impulseProd G B (fun i ↦ G.tau i ≤ G.node k.castSucc)
      let Q₂ := impulseProd G B (fun i ↦ G.node k.castSucc < G.tau i)
      have h_u₃ : Tendsto (fun t ↦ S.realOperator (t - τ) v₃)
          (𝓝[Icc (G.node k.castSucc) (G.node k.succ)] t₀) (𝓝 (S.realOperator (t₀ - τ) v₃)) :=
        S.tendsto_realOperator_apply
          (((continuous_id.sub continuous_const).tendsto t₀).mono_left nhdsWithin_le_nhds)
          tendsto_const_nhds
      have h_u₂ : Tendsto (fun t ↦ S.realOperator (G.omega - t) (Q₂ (S.realOperator (t - τ) v₃)))
          (𝓝[Icc (G.node k.castSucc) (G.node k.succ)] t₀)
          (𝓝 (S.realOperator (G.omega - t₀) (Q₂ (S.realOperator (t₀ - τ) v₃)))) :=
        S.tendsto_realOperator_apply
          (((continuous_const.sub continuous_id).tendsto t₀).mono_left nhdsWithin_le_nhds)
          ((Q₂.continuous.tendsto _).comp h_u₃)
      have h_u₁ : Tendsto (fun t ↦ S.realOperator t (Q₁ (Rinv (S.realOperator (G.omega - t)
          (Q₂ (S.realOperator (t - τ) v₃))))))
          (𝓝[Icc (G.node k.castSucc) (G.node k.succ)] t₀)
          (𝓝 (S.realOperator t₀ (Q₁ (Rinv (S.realOperator (G.omega - t₀)
            (Q₂ (S.realOperator (t₀ - τ) v₃))))))) :=
        S.tendsto_realOperator_apply ((continuous_id.tendsto t₀).mono_left nhdsWithin_le_nhds)
          ((Q₁.continuous.tendsto _).comp ((Rinv.continuous.tendsto _).comp h_u₂))
      simpa [add_apply, ContinuousLinearMap.comp_apply] using h_u₁.add h_u₃
    · have hev : ∀ᶠ t in 𝓝[Icc (G.node k.castSucc) (G.node k.succ)] t₀,
          pieceKernelOp G S B Rinv k t τ (h τ) =
            S.realOperator t ((impulseProd G B (fun i ↦ G.tau i ≤ G.node k.castSucc))
              (Rinv (S.realOperator (G.omega - τ)
                (impulseProd G B (fun i ↦ τ < G.tau i) (h τ))))) := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hgt)] with t ht
        simp [pieceKernelOp, not_lt_of_gt ht]
      simp only [pieceKernelOp, not_lt_of_gt hgt, ↓reduceIte]
      refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
      exact ((S.continuous_realOperator_apply _).tendsto t₀).mono_left nhdsWithin_le_nhds

/-- Continuity of the impulse sum `t ↦ ∑ i, pieceImpulseOp k t i (d i)` on
`[G.node k.castSucc, G.node k.succ]`. -/
lemma continuousOn_sum_pieceImpulseOp [CompleteSpace X] (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X)
    (d : Fin G.numImpulses → X) (k : Fin (G.numImpulses + 1)) :
    ContinuousOn (fun t ↦ ∑ i : Fin G.numImpulses, pieceImpulseOp G S B Rinv k t i (d i))
      (Icc (G.node k.castSucc) (G.node k.succ)) := by
  have hterm : ∀ i : Fin G.numImpulses,
      ContinuousOn (fun t ↦ pieceImpulseOp G S B Rinv k t i (d i))
        (Icc (G.node k.castSucc) (G.node k.succ)) := by
    intro i; by_cases hle_a : G.tau i ≤ G.node k.castSucc
    · let v₃ := impulseProd G B (fun j ↦ G.tau i < G.tau j ∧ G.tau j ≤ G.node k.castSucc) (d i)
      let Q₁ := impulseProd G B (fun j ↦ G.tau j ≤ G.node k.castSucc)
      let Q₂ := impulseProd G B (fun j ↦ G.node k.castSucc < G.tau j)
      have hc₃ : Continuous (fun t : ℝ ↦ S.realOperator (t - G.tau i) v₃) :=
        (S.continuous_realOperator_apply v₃).comp (continuous_id.sub continuous_const)
      have hc₂ : Continuous (fun t : ℝ ↦
          S.realOperator (G.omega - t) (Q₂ (S.realOperator (t - G.tau i) v₃))) :=
        continuous_iff_continuousAt.mpr fun t ↦ S.tendsto_realOperator_apply
          ((continuous_const.sub continuous_id).tendsto t)
          ((Q₂.continuous.tendsto _).comp (hc₃.tendsto t))
      have hc₁ : Continuous (fun t : ℝ ↦ S.realOperator t (Q₁ (Rinv
          (S.realOperator (G.omega - t) (Q₂ (S.realOperator (t - G.tau i) v₃)))))) :=
        continuous_iff_continuousAt.mpr fun t ↦ S.tendsto_realOperator_apply
          (continuous_id.tendsto t)
          ((Q₁.continuous.tendsto _).comp ((Rinv.continuous.tendsto _).comp (hc₂.tendsto t)))
      refine (hc₁.add hc₃).continuousOn.congr fun t _ ↦ ?_
      simp [pieceImpulseOp, hle_a, v₃, Q₁, Q₂]
    · let w := (impulseProd G B (fun j ↦ G.tau j ≤ G.node k.castSucc))
          (Rinv (S.realOperator (G.omega - G.tau i)
            (impulseProd G B (fun j ↦ G.tau i < G.tau j) (d i))))
      refine (S.continuous_realOperator_apply w).continuousOn.congr fun t _ ↦ ?_
      simp [pieceImpulseOp, hle_a, w]
  refine Finset.induction_on Finset.univ (by simp [continuousOn_const]) ?_
  intro a s ha ih; simp only [Finset.sum_insert ha]; exact (hterm a).add ih

private lemma greenOpApply_eq_pieceKernelOp_of_mem (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X)
    (d : Fin G.numImpulses → X) (h : ℝ → X) (k : Fin (G.numImpulses + 1))
    {t : ℝ} (ht : t ∈ G.pieceSet k) :
    greenOpApply G S B Rinv d h t =
      (∫ τ in (0 : ℝ)..G.omega, pieceKernelOp G S B Rinv k t τ (h τ)) +
        ∑ i : Fin G.numImpulses, pieceImpulseOp G S B Rinv k t i (d i) := by
  dsimp only [greenOpApply]; congr 1
  · exact intervalIntegral.integral_congr fun τ _ ↦
      congrArg (· (h τ)) (pieceKernelOp_eq_greenKernel G S B Rinv k ht τ).symm
  · exact Finset.sum_congr rfl fun i _ ↦
      congrArg (· (d i)) (pieceImpulseOp_eq_greenKernel G S B Rinv k ht i).symm

private lemma tendsto_pieceKernelOp_right [CompleteSpace X] (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X)
    (d : Fin G.numImpulses → X) (h : ℝ → X) (k : Fin (G.numImpulses + 1))
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Icc 0 G.omega)))
    {K : ℝ} (hh_bdd : ∀ᵐ τ ∂volume.restrict (Icc 0 G.omega), ‖h τ‖ ≤ K) :
    let F_k : ℝ → X := fun t ↦
      (∫ τ in (0 : ℝ)..G.omega, pieceKernelOp G S B Rinv k t τ (h τ)) +
        ∑ i : Fin G.numImpulses, pieceImpulseOp G S B Rinv k t i (d i)
    Tendsto F_k (𝓝[>] (G.node k.castSucc)) (𝓝 (F_k (G.node k.castSucc))) := by
  intro F_k; have hab := G.node_strictMono (Fin.castSucc_lt_succ (i := k))
  have hcont : ContinuousOn F_k (Icc (G.node k.castSucc) (G.node k.succ)) :=
    (continuousOn_integral_pieceKernelOp G S B Rinv k hh_meas hh_bdd).add
      (continuousOn_sum_pieceImpulseOp G S B Rinv d k)
  exact (hcont _ (left_mem_Icc.mpr hab.le)).mono_left (nhdsWithin_le_iff.mpr (mem_nhdsWithin.mpr
    ⟨Iio (G.node k.succ), isOpen_Iio, hab, fun _ hs ↦ ⟨le_of_lt hs.2, le_of_lt hs.1⟩⟩))

/-- Package `greenOpApply G S B Rinv d h` as an element of `PiecewiseContOn G X` whenever `h` is
strongly measurable and a.e. bounded on `[0, G.omega]`. -/
def greenOpPiecewise [CompleteSpace X] (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X)
    (d : Fin G.numImpulses → X) (h : ℝ → X)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Icc 0 G.omega)))
    (hh_bdd : ∃ K : ℝ, ∀ᵐ τ ∂volume.restrict (Icc 0 G.omega), ‖h τ‖ ≤ K) :
    PiecewiseContOn G X :=
  PiecewiseContOn.ofPiecewise (greenOpApply G S B Rinv d h)
    (fun k ↦ by
      obtain ⟨_, hK⟩ := hh_bdd
      have hsub : G.pieceSet k ⊆ Icc (G.node k.castSucc) (G.node k.succ) := by
        by_cases hk : k = 0
        · subst hk; rw [G.pieceSet_zero]; exact Subset.rfl
        · rw [G.pieceSet_of_ne_zero hk]; exact Ioc_subset_Icc_self
      exact (((continuousOn_integral_pieceKernelOp G S B Rinv k hh_meas hK).add
        (continuousOn_sum_pieceImpulseOp G S B Rinv d k)).mono hsub).congr
        fun t ht ↦ greenOpApply_eq_pieceKernelOp_of_mem G S B Rinv d h k ht)
    (fun k hk ↦ by
      obtain ⟨_, hK⟩ := hh_bdd
      refine ⟨_, (tendsto_pieceKernelOp_right G S B Rinv d h k hh_meas hK).congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (G.node_strictMono (Fin.castSucc_lt_succ (i := k)))] with t ht
      exact (greenOpApply_eq_pieceKernelOp_of_mem G S B Rinv d h k
        (by rw [G.pieceSet_of_ne_zero hk]; exact ⟨ht.1, ht.2.le⟩)).symm)

@[simp]
lemma greenOpPiecewise_apply_of_mem [CompleteSpace X] (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X)
    (d : Fin G.numImpulses → X) (h : ℝ → X)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Icc 0 G.omega)))
    (hh_bdd : ∃ K : ℝ, ∀ᵐ τ ∂volume.restrict (Icc 0 G.omega), ‖h τ‖ ≤ K)
    {t : ℝ} (ht : t ∈ Icc 0 G.omega) :
    greenOpPiecewise G S B Rinv d h hh_meas hh_bdd t = greenOpApply G S B Rinv d h t :=
  PiecewiseContOn.ofPiecewise_apply_of_mem (G := G) _ _ _ ht

/-- Explicit continuous extension formula for `(greenOpPiecewise ... h).pieceExt k t` on the closed
subinterval `[G.node k.castSucc, G.node k.succ]`. -/
lemma greenOpPiecewise_pieceExt_eq [CompleteSpace X] (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X)
    (d : Fin G.numImpulses → X) (h : ℝ → X)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Icc 0 G.omega)))
    (hh_bdd : ∃ K : ℝ, ∀ᵐ τ ∂volume.restrict (Icc 0 G.omega), ‖h τ‖ ≤ K)
    (k : Fin (G.numImpulses + 1))
    {t : ℝ} (ht : t ∈ Icc (G.node k.castSucc) (G.node k.succ)) :
    (greenOpPiecewise G S B Rinv d h hh_meas hh_bdd).pieceExt k t =
      (∫ τ in (0 : ℝ)..G.omega, pieceKernelOp G S B Rinv k t τ (h τ)) +
        ∑ i : Fin G.numImpulses, pieceImpulseOp G S B Rinv k t i (d i) := by
  let y := greenOpPiecewise G S B Rinv d h hh_meas hh_bdd; obtain ⟨K, hK⟩ := hh_bdd
  have h_on_piece : ∀ {s : ℝ}, s ∈ G.pieceSet k → y.pieceExt k s =
      (∫ τ in (0 : ℝ)..G.omega, pieceKernelOp G S B Rinv k s τ (h τ)) +
        ∑ i : Fin G.numImpulses, pieceImpulseOp G S B Rinv k s i (d i) := fun {s} hs ↦ by
    rw [y.pieceExt_eq_of_mem_pieceSet k hs]; dsimp only [y]
    rw [greenOpPiecewise_apply_of_mem G S B Rinv d h hh_meas ⟨K, hK⟩ (G.pieceSet_subset_Icc k hs)]
    exact greenOpApply_eq_pieceKernelOp_of_mem G S B Rinv d h k hs
  by_cases hk : k = 0
  · subst hk; exact h_on_piece (by rw [G.pieceSet_zero]; exact ht)
  · rcases eq_or_lt_of_le ht.1 with rfl | hat
    · have hab := G.node_strictMono (Fin.castSucc_lt_succ (i := k))
      have h1 : Tendsto (y.pieceExt k) (𝓝[>] (G.node k.castSucc))
          (𝓝 (y.pieceExt k (G.node k.castSucc))) :=
        ((y.continuousOn_pieceExt k) _ (left_mem_Icc.mpr hab.le)).mono_left
          (nhdsWithin_le_iff.mpr (mem_nhdsWithin.mpr
            ⟨Iio (G.node k.succ), isOpen_Iio, hab, fun _ hs ↦ ⟨le_of_lt hs.2, le_of_lt hs.1⟩⟩))
      refine tendsto_nhds_unique (h1.congr' ?_)
        (tendsto_pieceKernelOp_right G S B Rinv d h k hh_meas hK)
      filter_upwards [Ioo_mem_nhdsGT hab] with s hs
      exact h_on_piece (by rw [G.pieceSet_of_ne_zero hk]; exact ⟨hs.1, hs.2.le⟩)
    · exact h_on_piece (by rw [G.pieceSet_of_ne_zero hk]; exact ⟨hat, ht.2⟩)

/-- Uniform norm bound `‖greenOpPiecewise ... h‖ ≤ K * boundC2 + boundC1` whenever
`‖h τ‖ ≤ K` a.e. on `[0, G.omega]`. -/
theorem norm_greenOpPiecewise_le [CompleteSpace X] (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X)
    (d : Fin G.numImpulses → X) {M γ K : ℝ} (hS : S.HasGrowthBound γ M)
    (hcomm : ∀ (i : Fin G.numImpulses) (s : ℝ), 0 ≤ s →
      (S.realOperator s).comp ((B i).restrictScalars ℝ) =
        ((B i).restrictScalars ℝ).comp (S.realOperator s))
    (hK : 0 ≤ K) (h : ℝ → X)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Icc 0 G.omega)))
    (hh_bdd : ∀ᵐ τ ∂volume.restrict (Icc 0 G.omega), ‖h τ‖ ≤ K) :
    ‖greenOpPiecewise G S B Rinv d h hh_meas ⟨K, hh_bdd⟩‖ ≤
      K * boundC2 G B Rinv M γ + boundC1 G B Rinv d M γ := by
  have hM : 0 ≤ M := zero_le_one.trans hS.one_le
  let P := impulseProdBound G B; let c₁ := M ^ 2 * P ^ 2 * ‖Rinv‖; let c₂ := M * P
  have hh_bdd_ioc : ∀ᵐ τ ∂volume.restrict (Ioc 0 G.omega), ‖h τ‖ ≤ K :=
    hh_bdd.filter_mono (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
  refine PiecewiseContOn.norm_le_of_forall
    (add_nonneg (mul_nonneg hK (boundC2_nonneg G B Rinv hM γ))
      (boundC1_nonneg G B Rinv d hM γ)) fun t ht ↦ ?_
  rw [greenOpPiecewise_apply_of_mem G S B Rinv d h hh_meas ⟨K, hh_bdd⟩ ht]
  dsimp only [greenOpApply]
  have hf_int : IntervalIntegrable (fun τ ↦ ‖greenKernel G S B Rinv t τ (h τ)‖)
      volume 0 G.omega := by
    obtain ⟨k, hk, -⟩ := G.existsUnique_mem_pieceSet ht
    have hmeas_g : AEStronglyMeasurable (fun τ ↦ greenKernel G S B Rinv t τ (h τ))
        (volume.restrict (Ioc 0 G.omega)) :=
      (aestronglyMeasurable_pieceKernelOp_apply G S B Rinv k t hh_meas).congr
        (Filter.Eventually.of_forall fun τ ↦
          congrArg (· (h τ)) (pieceKernelOp_eq_greenKernel G S B Rinv k hk τ))
    let E := max (Real.exp (γ * G.omega)) 1
    let C_g := (M * P ^ 2 * ‖Rinv‖ * E + P) * M * E
    have hP_nn := impulseProdBound_nonneg G B
    have hE_nn : 0 ≤ E := zero_le_one.trans (le_max_right _ _)
    have hCg_nn : 0 ≤ C_g := by positivity
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le G.omega_pos.le]
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := C_g * K)).mono'
      hmeas_g.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hh_bdd_ioc] with τ hτ hKτ
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (norm_greenKernel_le G S B Rinv hS hcomm ht (Ioc_subset_Icc_self hτ))
        hKτ (norm_nonneg _) hCg_nn)
  have hint_bound :
      ‖∫ τ in (0 : ℝ)..G.omega, greenKernel G S B Rinv t τ (h τ)‖ ≤
        K * boundC2 G B Rinv M γ := by
    have hbdd_0t : ∀ᵐ τ ∂volume.restrict (Ioc 0 t), ‖h τ‖ ≤ K :=
      hh_bdd.filter_mono (ae_mono
        (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) le_rfl))
    have hbdd_tw : ∀ᵐ τ ∂volume.restrict (Ioc t G.omega), ‖h τ‖ ≤ K :=
      hh_bdd.filter_mono (ae_mono
        (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht.1)) le_rfl))
    have hne_t : ∀ᵐ τ ∂volume.restrict (Ioc 0 t), τ ≠ t :=
      ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr (measure_singleton t))
    have hsplit := integral_le_piecewise_of_nonneg_ae ht.1 ht.2 hf_int
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hne_t, hbdd_0t] with τ hτ hne hKτ
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          ((mul_le_mul_of_nonneg_left hKτ (norm_nonneg _)).trans
            ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left
              (norm_greenKernel_le_exp_of_lt G S B Rinv hS hcomm ht.1 ht.2
                (lt_of_le_of_ne hτ.2 hne) (hτ.2.trans ht.2)) hK))))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hbdd_tw] with τ hτ hKτ
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          ((mul_le_mul_of_nonneg_left hKτ (norm_nonneg _)).trans
            ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left
              (norm_greenKernel_le_exp_of_le G S B Rinv hS ht.1 hτ.1.le hτ.2) hK))))
      ((((intervalIntegrable_exp_const_sub γ (G.omega + t) 0 t).const_mul c₁).add
        ((intervalIntegrable_exp_const_sub γ t 0 t).const_mul c₂)).const_mul K)
      (((intervalIntegrable_exp_const_sub γ (G.omega + t) t G.omega).const_mul c₁).const_mul K)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← mul_add]
      at hsplit
    exact (intervalIntegral.norm_integral_le_integral_norm G.omega_pos.le).trans (hsplit.trans
      (mul_le_mul_of_nonneg_left (integral_exp_kernel_combo_le G B Rinv hM ht) hK))
  exact (norm_add_le _ _).trans (add_le_add hint_bound
    ((norm_sum_le _ _).trans
      (sum_norm_greenKernel_apply_impulse_le G S B Rinv d hS hcomm ht)))

/-- In finite dimensions, a strongly continuous semigroup `S.realOperator : ℝ → (X →L[ℝ] X)` is
continuous in operator norm. -/
theorem continuous_realOperator_of_finiteDimensional [FiniteDimensional ℂ X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) :
    Continuous (fun t : ℝ ↦ S.realOperator t) := by
  have : FiniteDimensional ℝ X := FiniteDimensional.trans ℝ ℂ X
  let b := Module.Free.chooseBasis ℝ X
  let e : (Module.Free.ChooseBasisIndex ℝ X → X) ≃ₗ[ℝ] (X →ₗ[ℝ] X) := b.constr ℝ
  let constrCLM : (Module.Free.ChooseBasisIndex ℝ X → X) →ₗ[ℝ] (X →L[ℝ] X) :=
    LinearMap.toContinuousLinearMap.comp e.toLinearMap
  have heq : (fun t : ℝ ↦ S.realOperator t) =
      constrCLM ∘ (fun t : ℝ ↦ fun i ↦ S.realOperator t (b i)) := by
    funext t; ext x; exact LinearMap.congr_fun (b.ext fun i ↦ by simp [constrCLM, e]) x
  rw [heq]; exact (LinearMap.continuous_of_finiteDimensional constrCLM).comp
    (continuous_pi fun i ↦ S.continuous_realOperator_apply (b i))

private lemma opNorm_comp_sub_comp_le (A₁ A₂ B₁ B₂ : X →L[ℝ] X) :
    ‖A₁.comp B₁ - A₂.comp B₂‖ ≤ ‖A₁ - A₂‖ * ‖B₁‖ + ‖A₂‖ * ‖B₁ - B₂‖ := by
  rw [show A₁.comp B₁ - A₂.comp B₂ = (A₁ - A₂).comp B₁ + A₂.comp (B₁ - B₂) by ext x; simp]
  exact (norm_add_le _ _).trans (add_le_add
    (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _))

private lemma integral_norm_pieceKernelOp_sub_apply_le [CompleteSpace X] (G : ImpulsiveGrid)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X)
    {M γ K : ℝ} (hS : S.HasGrowthBound γ M) (hK : 0 ≤ K)
    (k : Fin (G.numImpulses + 1))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (G.node k.castSucc) (G.node k.succ))
    (ht₂ : t₂ ∈ Icc (G.node k.castSucc) (G.node k.succ)) (ht₁₂ : t₁ ≤ t₂)
    {η : ℝ} (hη : 0 ≤ η)
    (hmod : ∀ s₁ ∈ Icc 0 G.omega, ∀ s₂ ∈ Icc 0 G.omega,
      |s₁ - s₂| ≤ t₂ - t₁ → ‖S.realOperator s₁ - S.realOperator s₂‖ ≤ η)
    {h : ℝ → X} (hh_meas : AEStronglyMeasurable h (volume.restrict (Icc 0 G.omega)))
    (hh_bdd : ∀ᵐ τ ∂volume.restrict (Icc 0 G.omega), ‖h τ‖ ≤ K) :
    (∫ τ in (0 : ℝ)..G.omega,
      ‖(pieceKernelOp G S B Rinv k t₁ τ - pieceKernelOp G S B Rinv k t₂ τ) (h τ)‖) ≤
      K * (G.omega * ((M * impulseProdBound G B * max (Real.exp (γ * G.omega)) 1) ^ 2 *
        impulseProdBound G B * ‖Rinv‖ * 3 +
        (M ^ 2 * (impulseProdBound G B) ^ 2 * ‖Rinv‖ *
          (max (Real.exp (γ * G.omega)) 1) ^ 2 + 1) * impulseProdBound G B) * η +
      2 * ((M ^ 2 * (impulseProdBound G B) ^ 2 * ‖Rinv‖ *
        (max (Real.exp (γ * G.omega)) 1) ^ 2 + 1) *
        (M * impulseProdBound G B * max (Real.exp (γ * G.omega)) 1)) * (t₂ - t₁)) := by
  have hM : 0 ≤ M := zero_le_one.trans hS.one_le
  let P := impulseProdBound G B; have hP1 := one_le_impulseProdBound G B
  have hP := impulseProdBound_nonneg G B
  let E := max (Real.exp (γ * G.omega)) 1; have hE1 : 1 ≤ E := le_max_right _ _
  have hE : 0 ≤ E := zero_le_one.trans hE1
  have ht₁_icc : t₁ ∈ Icc 0 G.omega :=
    ⟨(G.node_mem_Icc k.castSucc).1.trans ht₁.1, ht₁.2.trans (G.node_mem_Icc k.succ).2⟩
  have ht₂_icc : t₂ ∈ Icc 0 G.omega :=
    ⟨(G.node_mem_Icc k.castSucc).1.trans ht₂.1, ht₂.2.trans (G.node_mem_Icc k.succ).2⟩
  let C_op := (M ^ 2 * P ^ 2 * ‖Rinv‖ * E ^ 2 + 1) * (M * P * E)
  let C_lin := (M * P * E) ^ 2 * P * ‖Rinv‖ * 3 + (M ^ 2 * P ^ 2 * ‖Rinv‖ * E ^ 2 + 1) * P
  have hCop : 0 ≤ C_op := by positivity
  have hClin : 0 ≤ C_lin := by positivity
  have hSt : ∀ s ∈ Icc 0 G.omega, ‖S.realOperator s‖ ≤ M * E := fun s hs ↦
    (hS.bound s hs.1).trans (mul_le_mul_of_nonneg_left (exp_mul_le_max hs.1 hs.2) hM)
  have hη_t := hmod t₁ ht₁_icc t₂ ht₂_icc (by rw [abs_of_nonpos (sub_nonpos.mpr ht₁₂)]; linarith)
  have h_branch1 : ∀ τ ∈ Ico 0 t₁,
      ‖pieceKernelOp G S B Rinv k t₁ τ - pieceKernelOp G S B Rinv k t₂ τ‖ ≤ C_lin * η := by
    intro τ hτ; have hτt₂ : τ < t₂ := hτ.2.trans_le ht₁₂
    dsimp only [pieceKernelOp]; simp only [hτ.2, hτt₂, ↓reduceIte]
    let Q₁ := impulseProd G B (fun i ↦ G.tau i ≤ G.node k.castSucc)
    let Q₂ := impulseProd G B (fun i ↦ G.node k.castSucc < G.tau i)
    let Q₃ := impulseProd G B (fun i ↦ τ < G.tau i ∧ G.tau i ≤ G.node k.castSucc)
    let L : ℝ → X →L[ℝ] X := fun s ↦
      (S.realOperator s).comp (Q₁.comp (Rinv.comp ((S.realOperator (G.omega - s)).comp Q₂))) +
        ContinuousLinearMap.id ℝ X
    let R : ℝ → X →L[ℝ] X := fun s ↦ (S.realOperator (s - τ)).comp Q₃
    have hL_norm : ‖L t₂‖ ≤ M ^ 2 * P ^ 2 * ‖Rinv‖ * E ^ 2 + 1 :=
      (norm_add_le _ _).trans (add_le_add ((opNorm_comp5_bound (hSt t₂ ht₂_icc)
        (norm_impulseProd_le G B (fun i ↦ G.tau i ≤ G.node k.castSucc)) (le_refl ‖Rinv‖)
        (hSt (G.omega - t₂) ⟨sub_nonneg.mpr ht₂_icc.2, by linarith [ht₂_icc.1]⟩)
        (norm_impulseProd_le G B (fun i ↦ G.node k.castSucc < G.tau i))).trans_eq (by ring))
        ContinuousLinearMap.norm_id_le)
    have hR_norm : ‖R t₁‖ ≤ M * P * E :=
      (opNorm_comp2_bound (hSt (t₁ - τ) ⟨sub_nonneg.mpr hτ.2.le, by linarith [hτ.1, ht₁_icc.2]⟩)
        (norm_impulseProd_le G B (fun i ↦ τ < G.tau i ∧ G.tau i ≤ G.node k.castSucc))).trans_eq
        (by ring)
    have hR_diff : ‖R t₁ - R t₂‖ ≤ P * η := by
      rw [show R t₁ - R t₂ = (S.realOperator (t₁ - τ) - S.realOperator (t₂ - τ)).comp Q₃ by
        ext x; simp [R]]
      have hη₁ := hmod (t₁ - τ) ⟨sub_nonneg.mpr hτ.2.le, by linarith [hτ.1, ht₁_icc.2]⟩
        (t₂ - τ) ⟨sub_nonneg.mpr hτt₂.le, by linarith [hτ.1, ht₂_icc.2]⟩
        (by rw [abs_of_nonpos (by linarith)]; linarith)
      exact (opNorm_comp2_bound hη₁
        (norm_impulseProd_le G B (fun i ↦ τ < G.tau i ∧ G.tau i ≤ G.node k.castSucc))).trans_eq
        (mul_comm _ _)
    have hL_diff : ‖L t₁ - L t₂‖ ≤ 2 * (M * E * P ^ 2 * ‖Rinv‖) * η := by
      rw [show L t₁ - L t₂ = (S.realOperator t₁ - S.realOperator t₂).comp
            (Q₁.comp (Rinv.comp ((S.realOperator (G.omega - t₁)).comp Q₂))) +
          (S.realOperator t₂).comp (Q₁.comp (Rinv.comp
            ((S.realOperator (G.omega - t₁) - S.realOperator (G.omega - t₂)).comp Q₂))) by
        ext x; simp [L, sub_add_sub_cancel]]
      have hη_ωt := hmod (G.omega - t₁) ⟨sub_nonneg.mpr ht₁_icc.2, by linarith [ht₁_icc.1]⟩
        (G.omega - t₂) ⟨sub_nonneg.mpr ht₂_icc.2, by linarith [ht₂_icc.1]⟩
        (by rw [abs_of_nonneg (by linarith)]; linarith)
      have htA := (opNorm_comp5_bound hη_t
        (norm_impulseProd_le G B (fun i ↦ G.tau i ≤ G.node k.castSucc)) (le_refl ‖Rinv‖)
        (hSt (G.omega - t₁) ⟨sub_nonneg.mpr ht₁_icc.2, by linarith [ht₁_icc.1]⟩)
        (norm_impulseProd_le G B (fun i ↦ G.node k.castSucc < G.tau i))).trans_eq
        (show η * P * ‖Rinv‖ * (M * E) * P = M * E * P ^ 2 * ‖Rinv‖ * η by ring)
      have htB := (opNorm_comp5_bound (hSt t₂ ht₂_icc)
        (norm_impulseProd_le G B (fun i ↦ G.tau i ≤ G.node k.castSucc))
        (le_refl ‖Rinv‖) hη_ωt
        (norm_impulseProd_le G B (fun i ↦ G.node k.castSucc < G.tau i))).trans_eq
        (show M * E * P * ‖Rinv‖ * η * P = M * E * P ^ 2 * ‖Rinv‖ * η by ring)
      exact ((norm_add_le _ _).trans (add_le_add htA htB)).trans_eq (by ring)
    calc ‖(L t₁).comp (R t₁) - (L t₂).comp (R t₂)‖
      _ ≤ ‖L t₁ - L t₂‖ * ‖R t₁‖ + ‖L t₂‖ * ‖R t₁ - R t₂‖ := opNorm_comp_sub_comp_le _ _ _ _
      _ ≤ (2 * (M * E * P ^ 2 * ‖Rinv‖) * η) * (M * P * E) +
            (M ^ 2 * P ^ 2 * ‖Rinv‖ * E ^ 2 + 1) * (P * η) := by gcongr
      _ ≤ C_lin * η := by
          have : 1 ≤ E ^ 2 := by nlinarith
          have : 0 ≤ M ^ 2 * P ^ 3 * ‖Rinv‖ * η := by positivity
          dsimp [C_lin]; nlinarith
  have h_branch2 : ∀ τ ∈ Icc t₂ G.omega,
      ‖pieceKernelOp G S B Rinv k t₁ τ - pieceKernelOp G S B Rinv k t₂ τ‖ ≤ C_lin * η := by
    intro τ hτ; dsimp only [pieceKernelOp]
    simp only [not_lt_of_ge (ht₁₂.trans hτ.1), not_lt_of_ge hτ.1, ↓reduceIte]
    rw [show (S.realOperator t₁).comp ((impulseProd G B (fun i ↦ G.tau i ≤ G.node k.castSucc)).comp
          (Rinv.comp ((S.realOperator (G.omega - τ)).comp
            (impulseProd G B (fun i ↦ τ < G.tau i))))) -
        (S.realOperator t₂).comp ((impulseProd G B (fun i ↦ G.tau i ≤ G.node k.castSucc)).comp
          (Rinv.comp ((S.realOperator (G.omega - τ)).comp
            (impulseProd G B (fun i ↦ τ < G.tau i))))) =
        (S.realOperator t₁ - S.realOperator t₂).comp
          ((impulseProd G B (fun i ↦ G.tau i ≤ G.node k.castSucc)).comp
            (Rinv.comp ((S.realOperator (G.omega - τ)).comp
              (impulseProd G B (fun i ↦ τ < G.tau i))))) by ext x; simp]
    have hbase := (opNorm_comp5_bound hη_t
      (norm_impulseProd_le G B (fun i ↦ G.tau i ≤ G.node k.castSucc)) (le_refl ‖Rinv‖)
      (hSt (G.omega - τ) ⟨sub_nonneg.mpr hτ.2, by linarith [ht₂_icc.1, hτ.1]⟩)
      (norm_impulseProd_le G B (fun i ↦ τ < G.tau i))).trans_eq
      (show η * P * ‖Rinv‖ * (M * E) * P = M * E * P ^ 2 * ‖Rinv‖ * η by ring)
    have hMPE := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hS.one_le hE1) hP1
    have h1 : M * E * P ^ 2 * ‖Rinv‖ ≤ (M * P * E) ^ 2 * P * ‖Rinv‖ * 3 := by
      have : 1 ≤ M * E * P * 3 := by linarith
      nlinarith [mul_nonneg (by positivity : 0 ≤ M * E * P ^ 2) (norm_nonneg Rinv)]
    have h2 : 0 ≤ (M ^ 2 * P ^ 2 * ‖Rinv‖ * E ^ 2 + 1) * P * η := by positivity
    have h3 : M * E * P ^ 2 * ‖Rinv‖ * η ≤ C_lin * η := by
      have := mul_le_mul_of_nonneg_right h1 hη; dsimp [C_lin]; linarith
    exact hbase.trans h3
  have h_mid : ∀ τ ∈ Icc 0 G.omega,
      ‖pieceKernelOp G S B Rinv k t₁ τ - pieceKernelOp G S B Rinv k t₂ τ‖ ≤ 2 * C_op := fun τ hτ ↦
    (norm_sub_le _ _).trans ((add_le_add (norm_pieceKernelOp_le G S B Rinv hS k ht₁ hτ)
      (norm_pieceKernelOp_le G S B Rinv hS k ht₂ hτ)).trans_eq (by ring))
  have h_apply_bound : ∀ {τ Bnd : ℝ}, ‖h τ‖ ≤ K → 0 ≤ Bnd →
      ‖pieceKernelOp G S B Rinv k t₁ τ - pieceKernelOp G S B Rinv k t₂ τ‖ ≤ Bnd →
      ‖(pieceKernelOp G S B Rinv k t₁ τ - pieceKernelOp G S B Rinv k t₂ τ) (h τ)‖ ≤ K * Bnd :=
    fun {τ _} hKτ hBnd hle ↦ (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul hle hKτ (norm_nonneg _) hBnd).trans_eq (mul_comm _ _))
  have hh_bdd_ioc : ∀ᵐ τ ∂volume.restrict (Ioc 0 G.omega), ‖h τ‖ ≤ K :=
    hh_bdd.filter_mono (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
  have hf_int : IntervalIntegrable
      (fun τ ↦ ‖(pieceKernelOp G S B Rinv k t₁ τ - pieceKernelOp G S B Rinv k t₂ τ) (h τ)‖)
      volume 0 G.omega := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le G.omega_pos.le]
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := K * (2 * C_op))).mono'
      (((aestronglyMeasurable_pieceKernelOp_apply G S B Rinv k t₁ hh_meas).sub
        (aestronglyMeasurable_pieceKernelOp_apply G S B Rinv k t₂ hh_meas)).norm) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hh_bdd_ioc] with τ hτ hKτ
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact h_apply_bound hKτ (by positivity) (h_mid τ (Ioc_subset_Icc_self hτ))
  have hf_int_lo : IntervalIntegrable
      (fun τ ↦ ‖(pieceKernelOp G S B Rinv k t₁ τ - pieceKernelOp G S B Rinv k t₂ τ) (h τ)‖)
      volume 0 t₂ :=
    hf_int.mono_set (by
      rw [uIcc_of_le ht₂_icc.1, uIcc_of_le G.omega_pos.le]; exact Icc_subset_Icc_right ht₂_icc.2)
  have hf_int_hi : IntervalIntegrable
      (fun τ ↦ ‖(pieceKernelOp G S B Rinv k t₁ τ - pieceKernelOp G S B Rinv k t₂ τ) (h τ)‖)
      volume t₂ G.omega :=
    hf_int.mono_set (by
      rw [uIcc_of_le ht₂_icc.2, uIcc_of_le G.omega_pos.le]; exact Icc_subset_Icc_left ht₂_icc.1)
  have hsplit0 := (intervalIntegral.integral_add_adjacent_intervals hf_int_lo hf_int_hi).symm
  have hstep1 : (∫ τ in t₂..G.omega,
      ‖(pieceKernelOp G S B Rinv k t₁ τ - pieceKernelOp G S B Rinv k t₂ τ) (h τ)‖) ≤
      K * (C_lin * η) * (G.omega - t₂) := by
    have hbdd_hi : ∀ᵐ τ ∂volume.restrict (Ioc t₂ G.omega), ‖h τ‖ ≤ K :=
      hh_bdd.filter_mono (ae_mono
        (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht₂_icc.1)) le_rfl))
    rw [intervalIntegral.integral_of_le ht₂_icc.2]
    refine (MeasureTheory.integral_mono_ae
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₂_icc.2).mp hf_int_hi)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₂_icc.2).mp
        ((continuous_const (y := K * (C_lin * η))).intervalIntegrable t₂ G.omega)) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc, hbdd_hi] with τ hτ hKτ
      exact h_apply_bound hKτ (by positivity) (h_branch2 τ ⟨hτ.1.le, hτ.2⟩)
    · rw [← intervalIntegral.integral_of_le ht₂_icc.2]
      simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hstep2 : (∫ τ in (0 : ℝ)..t₂,
      ‖(pieceKernelOp G S B Rinv k t₁ τ - pieceKernelOp G S B Rinv k t₂ τ) (h τ)‖) ≤
      K * (C_lin * η) * t₁ + K * (2 * C_op) * (t₂ - t₁) := by
    have hbdd_01 : ∀ᵐ τ ∂volume.restrict (Ioc 0 t₁), ‖h τ‖ ≤ K :=
      hh_bdd.filter_mono (ae_mono
        (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht₁_icc.2)) le_rfl))
    have hbdd_12 : ∀ᵐ τ ∂volume.restrict (Ioc t₁ t₂), ‖h τ‖ ≤ K :=
      hh_bdd.filter_mono (ae_mono (Measure.restrict_mono
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht₁_icc.1 ht₂_icc.2)) le_rfl))
    have hne_t1 : ∀ᵐ τ ∂volume.restrict (Ioc 0 t₁), τ ≠ t₁ :=
      ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr (measure_singleton t₁))
    refine (integral_le_piecewise_of_nonneg_ae ht₁_icc.1 ht₁₂ hf_int_lo
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hne_t1, hbdd_01] with τ hτ hne hKτ
        exact h_apply_bound hKτ (by positivity) (h_branch1 τ ⟨hτ.1.le, lt_of_le_of_ne hτ.2 hne⟩))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hbdd_12] with τ hτ hKτ
        exact h_apply_bound hKτ (by positivity)
          (h_mid τ ⟨ht₁_icc.1.trans hτ.1.le, hτ.2.trans ht₂_icc.2⟩))
      ((continuous_const (y := K * (C_lin * η))).intervalIntegrable 0 t₁)
      ((continuous_const (y := K * (2 * C_op))).intervalIntegrable t₁ t₂)).trans_eq ?_
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
  have hnonneg : 0 ≤ K * (C_lin * η) := mul_nonneg hK (mul_nonneg hClin hη)
  have hsum_t : t₁ + (G.omega - t₂) ≤ G.omega := by linarith
  have h12 : (∫ τ in (0 : ℝ)..G.omega,
      ‖(pieceKernelOp G S B Rinv k t₁ τ - pieceKernelOp G S B Rinv k t₂ τ) (h τ)‖) ≤
      K * (C_lin * η) * G.omega + K * (2 * C_op) * (t₂ - t₁) := by nlinarith
  exact h12.trans_eq (by dsimp [C_lin, C_op, P, E]; ring)

/-- **Piecewise equicontinuity of Green's integral operator**: when `X` is finite-dimensional, for
any `K ≥ 0` and any uniformly bounded family `{H j | j : ι}` of strongly measurable forcings
(`‖H j τ‖ ≤ K` a.e. on `[0, G.omega]`), the `k`-th continuous extensions `.toPieceCont k` of
`greenOpPiecewise G S B Rinv d (H j)` are equicontinuous on `[G.node k.castSucc, G.node k.succ]`
for every `k : Fin (G.numImpulses + 1)`. -/
theorem equicontinuous_greenOpPiecewise_toPieceCont [CompleteSpace X] [FiniteDimensional ℂ X]
    (G : ImpulsiveGrid) (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (B : Fin G.numImpulses → X →L[ℂ] X) (Rinv : X →L[ℝ] X)
    (d : Fin G.numImpulses → X) {K : ℝ} (hK : 0 ≤ K)
    {ι : Type*} (H : ι → ℝ → X)
    (hmeas : ∀ j : ι, AEStronglyMeasurable (H j) (volume.restrict (Icc 0 G.omega)))
    (hbdd : ∀ j : ι, ∀ᵐ τ ∂volume.restrict (Icc 0 G.omega), ‖H j τ‖ ≤ K)
    (k : Fin (G.numImpulses + 1)) :
    Equicontinuous (fun j : ι ↦
      ((greenOpPiecewise G S B Rinv d (H j) (hmeas j) ⟨K, hbdd j⟩).toPieceCont k :
        Icc (G.node k.castSucc) (G.node k.succ) → X)) := by
  have : FiniteDimensional ℝ X := FiniteDimensional.trans ℝ ℂ X
  have hω := G.omega_pos; obtain ⟨γ, M, hS⟩ := S.existsGrowthBound
  have hM : 0 ≤ M := zero_le_one.trans hS.one_le
  let P := impulseProdBound G B; have hP := impulseProdBound_nonneg G B
  let E := max (Real.exp (γ * G.omega)) 1
  let C_op := (M ^ 2 * P ^ 2 * ‖Rinv‖ * E ^ 2 + 1) * (M * P * E)
  let C_lin := (M * P * E) ^ 2 * P * ‖Rinv‖ * 3 + (M ^ 2 * P ^ 2 * ‖Rinv‖ * E ^ 2 + 1) * P
  have hCop : 0 ≤ C_op := by positivity
  intro t₂ u hu; obtain ⟨ε, hε, hεu⟩ := Metric.uniformity_basis_dist.mem_iff.mp hu
  have hden1 : 0 < 3 * (K + 1) * (G.omega * C_lin + 1) := by positivity
  let η : ℝ := ε / (3 * (K + 1) * (G.omega * C_lin + 1)); have hη_pos : 0 < η := div_pos hε hden1
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (continuous_realOperator_of_finiteDimensional S).continuousOn) η hη_pos
  let impSum : ℝ → X := fun t ↦ ∑ i : Fin G.numImpulses, pieceImpulseOp G S B Rinv k t i (d i)
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (continuousOn_sum_pieceImpulseOp G S B Rinv d k)) (ε / 3) (by linarith)
  have hden2 : 0 < 3 * (K + 1) * (2 * C_op + 1) := by positivity
  let δ₂ : ℝ := ε / (3 * (K + 1) * (2 * C_op + 1)); have hδ₂_pos : 0 < δ₂ := div_pos hε hden2
  refine Metric.nhds_basis_ball.mem_iff.mpr
    ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos), fun t₁ hdist j ↦ hεu ?_⟩
  rw [Metric.mem_ball] at hdist
  have hdist₁ : dist t₁.1 t₂.1 < δ₁ := hdist.trans_le (min_le_left _ _)
  have hdist₂ : dist t₁.1 t₂.1 < δ₂ := hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdist₃ : dist t₁.1 t₂.1 < δ₃ := hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hmod : ∀ s₁ ∈ Icc 0 G.omega, ∀ s₂ ∈ Icc 0 G.omega,
      |s₁ - s₂| ≤ |t₁.1 - t₂.1| → ‖S.realOperator s₁ - S.realOperator s₂‖ ≤ η :=
    fun s₁ hs₁ s₂ hs₂ h ↦ (dist_eq_norm _ _).symm.trans_le
      (hδ₁ s₁ hs₁ s₂ hs₂ (h.trans_lt (by simpa [Real.dist_eq] using hdist₁))).le
  let y := greenOpPiecewise G S B Rinv d (H j) (hmeas j) ⟨K, hbdd j⟩
  change dist (y.pieceExt k t₂.1) (y.pieceExt k t₁.1) < ε
  rw [dist_comm, dist_eq_norm,
    greenOpPiecewise_pieceExt_eq G S B Rinv d (H j) (hmeas j) ⟨K, hbdd j⟩ k t₁.2,
    greenOpPiecewise_pieceExt_eq G S B Rinv d (H j) (hmeas j) ⟨K, hbdd j⟩ k t₂.2]
  have hi : ∀ {s : ℝ}, s ∈ Icc (G.node k.castSucc) (G.node k.succ) →
      IntervalIntegrable (fun τ ↦ pieceKernelOp G S B Rinv k s τ (H j τ)) volume 0 G.omega := by
    intro s hs; rw [intervalIntegrable_iff_integrableOn_Ioc_of_le G.omega_pos.le]
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := C_op * K)).mono'
      (aestronglyMeasurable_pieceKernelOp_apply G S B Rinv k s (hmeas j)) ?_
    have hbdd_ioc : ∀ᵐ τ ∂volume.restrict (Ioc 0 G.omega), ‖H j τ‖ ≤ K :=
      (hbdd j).filter_mono (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hbdd_ioc] with τ hτ hKτ
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (norm_pieceKernelOp_le G S B Rinv hS k hs (Ioc_subset_Icc_self hτ))
        hKτ (norm_nonneg _) hCop)
  rw [show ((∫ τ in (0 : ℝ)..G.omega, pieceKernelOp G S B Rinv k t₁.1 τ (H j τ)) + impSum t₁.1) -
      ((∫ τ in (0 : ℝ)..G.omega, pieceKernelOp G S B Rinv k t₂.1 τ (H j τ)) + impSum t₂.1) =
      (∫ τ in (0 : ℝ)..G.omega,
        (pieceKernelOp G S B Rinv k t₁.1 τ - pieceKernelOp G S B Rinv k t₂.1 τ) (H j τ)) +
      (impSum t₁.1 - impSum t₂.1) by
    rw [add_sub_add_comm, ← intervalIntegral.integral_sub (hi t₁.2) (hi t₂.2)]; congr 1]
  have hint_le : ‖∫ τ in (0 : ℝ)..G.omega,
      (pieceKernelOp G S B Rinv k t₁.1 τ - pieceKernelOp G S B Rinv k t₂.1 τ) (H j τ)‖ ≤
      K * (G.omega * C_lin * η + 2 * C_op * |t₁.1 - t₂.1|) := by
    refine (intervalIntegral.norm_integral_le_integral_norm G.omega_pos.le).trans ?_
    rcases le_total t₁.1 t₂.1 with h12 | h21
    · have habs : |t₁.1 - t₂.1| = t₂.1 - t₁.1 := by rw [abs_of_nonpos (sub_nonpos.mpr h12)]; ring
      rw [habs]; exact integral_norm_pieceKernelOp_sub_apply_le G S B Rinv hS hK k t₁.2 t₂.2 h12
        hη_pos.le (fun s₁ hs₁ s₂ hs₂ hle ↦ hmod s₁ hs₁ s₂ hs₂ (habs.symm ▸ hle))
        (hmeas j) (hbdd j)
    · have habs : |t₁.1 - t₂.1| = t₁.1 - t₂.1 := abs_of_nonneg (sub_nonneg.mpr h21)
      rw [intervalIntegral.integral_congr fun τ _ ↦ by rw [← neg_sub, neg_apply, norm_neg], habs]
      exact integral_norm_pieceKernelOp_sub_apply_le G S B Rinv hS hK k t₂.2 t₁.2 h21
        hη_pos.le (fun s₁ hs₁ s₂ hs₂ hle ↦ hmod s₁ hs₁ s₂ hs₂ (habs.symm ▸ hle))
        (hmeas j) (hbdd j)
  have himp_lt : ‖impSum t₁.1 - impSum t₂.1‖ < ε / 3 :=
    (dist_eq_norm _ _).symm.trans_lt (hδ₃ t₁.1 t₁.2 t₂.1 t₂.2 hdist₃)
  have hdiv_le : ∀ {b δ : ℝ}, 0 ≤ b → δ = ε / (3 * (K + 1) * (b + 1)) → K * (b * δ) ≤ ε / 3 := by
    intro b δ hb hδ; have h1 : K * b ≤ (K + 1) * (b + 1) := by nlinarith
    have hne : (K + 1) * (b + 1) ≠ 0 := by positivity
    calc K * (b * δ) = (K * b) * δ := by ring
      _ ≤ ((K + 1) * (b + 1)) * δ := mul_le_mul_of_nonneg_right h1 (by rw [hδ]; positivity)
      _ = ε / 3 := by rw [hδ]; field_simp [hne]
  have hterm1 : K * (G.omega * C_lin * η) ≤ ε / 3 :=
    hdiv_le (b := G.omega * C_lin) (by positivity) rfl
  have hterm2 : K * (2 * C_op * |t₁.1 - t₂.1|) ≤ ε / 3 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by simpa [Real.dist_eq] using hdist₂.le) (by positivity)) hK).trans
      (hdiv_le (b := 2 * C_op) (by positivity) rfl)
  have htot := (norm_add_le _ _).trans_lt (add_lt_add_of_le_of_lt hint_le himp_lt)
  linarith

end GreenOperator

end Papers.arxiv_2203_05110

end
