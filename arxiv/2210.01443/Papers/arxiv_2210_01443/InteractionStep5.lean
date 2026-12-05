module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, "Analysis of
   the Rate of Convergence of an Over-Parametrized Deep Neural Network Estimate Learned by
   Gradient Descent", arXiv:2210.01443, https://arxiv.org/abs/2210.01443, DOI:
   https://doi.org/10.1109/tit.2025.3541181. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01443.InteractionStep5Pointwise

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Step 5 Empirical Excess-Risk Concentration Bound for Interaction DNNs

Step 5 `μn`-expectation bound (`interaction_step5_integral_le`) and support-bounded `L_2`
estimation error integrability (`integrable_interactionEstimator_l2_error_support`) under standard
Lean axioms for Kohler and Krzyżak (`arXiv:2210.01443`, `main.tex`).

## Main declarations

* `interaction_step5_integral_le`
* `integrable_interactionEstimator_l2_error_support`

## Source correspondence

* `main.tex` (`arXiv:2210.01443`), `\label{se4sub2}` Step 5
  (lines 1687–2012) and `\label{se4sub6}` (lines 2744–2785).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_01443

open Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped BigOperators ENNReal NNReal

section InteractionStep5

/-- Step 5 `μn`-expectation bound for fixed good initial weights `w0` in the interaction DNN model
(`\label{se4sub2}`, lines 1687–2012; `\label{se4sub6}`, lines 2744–2785). -/
theorem interaction_step5_integral_le {d dStar r L K_n K_tilde n : ℕ} (hn : 1 ≤ n)
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
    {c1 c2 c3 c4 tau kappa α_X u₀ M_cov : ℝ} (hc3 : 0 < c3) (hc4 : 0 < c4)
    (hα : 1 ≤ α_X) (hsupp : ∀ᵐ z ∂P, ∀ j : Fin d, |z.1 j| ≤ α_X)
    (hsupp_box : ∀ x ∈ (P.map (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → _)).support,
      ∀ j : Fin d, |x j| ≤ α_X)
    (hlog_ge1 : 1 ≤ c4 * Real.log n)
    (hu₀ : 0 < u₀) (hM_cov : 0 ≤ M_cov)
    (hKn_le : (K_n : ℝ) ≤ (n : ℝ) ^ kappa)
    (hBn_ge1 : 1 ≤ (c1 + 1) * Real.log n ^ 2)
    {L_n : ℝ} {t_n : ℕ} (hL_pos : 0 < L_n) (hc3L : 2 * c3 ≤ L_n) (ht : 1 ≤ t_n)
    (hpl_pow : (1 - 2 * c3 / L_n) ^ t_n ≤ 1 / (n : ℝ))
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm_meas : Measurable m)
    (hm_clamped_bdd : ∀ x, |clampedRegFn P m x| ≤ c4 * Real.log n)
    {w_tgt : InteractionDNNWeights K_tilde d dStar r L}
    (hw_out : ∀ (I : {S : Finset (Fin d) // S.card = dStar}) (k : Fin K_tilde),
      |interactionSlice I w_tgt (.outer k)| ≤ c1 * Real.log n ^ 2)
    (hw_pert_bdd : ∀ wBar : InteractionDNNWeights K_tilde d dStar r L,
      (∀ (I : {S : Finset (Fin d) // S.card = dStar})
        (k : Fin K_tilde) (i : Fin r) (j : Fin (dStar + 1)),
        |interactionSlice I wBar (.input k i j) -
          interactionSlice I w_tgt (.input k i j)| ≤ Real.log n) →
      (∀ (I : {S : Finset (Fin d) // S.card = dStar})
        (l : Fin (L - 1)) (k : Fin K_tilde) (i : Fin r) (j : Fin (r + 1)),
        |interactionSlice I wBar (.hidden l k i j) -
          interactionSlice I w_tgt (.hidden l k i j)| ≤ Real.log n) →
      ∀ x ∈ (P.map (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → _)).support,
        |∑ I : {S : Finset (Fin d) // S.card = dStar}, ∑ k : Fin K_tilde,
          interactionSlice I w_tgt (.outer k) *
            parallelSubNet Real.sigmoid (interactionSlice I wBar) k (coordSubspaceProj I x)| ≤
          c4 * Real.log n)
    (approxSup : ℝ)
    (happrox_sup_ge : ∀ wBar : InteractionDNNWeights K_tilde d dStar r L,
      (∀ (I : {S : Finset (Fin d) // S.card = dStar})
        (k : Fin K_tilde) (i : Fin r) (j : Fin (dStar + 1)),
        |interactionSlice I wBar (.input k i j) -
          interactionSlice I w_tgt (.input k i j)| ≤ Real.log n) →
      (∀ (I : {S : Finset (Fin d) // S.card = dStar})
        (l : Fin (L - 1)) (k : Fin K_tilde) (i : Fin r) (j : Fin (r + 1)),
        |interactionSlice I wBar (.hidden l k i j) -
          interactionSlice I w_tgt (.hidden l k i j)| ≤ Real.log n) →
      ∫ x : EuclideanSpace ℝ (Fin d),
        ((∑ I : {S : Finset (Fin d) // S.card = dStar}, ∑ k : Fin K_tilde,
          interactionSlice I w_tgt (.outer k) *
            parallelSubNet Real.sigmoid (interactionSlice I wBar) k (coordSubspaceProj I x)) -
          m x) ^ 2 ∂(P.map Prod.fst) ≤ approxSup)
    (happrox_nn : 0 ≤ approxSup)
    (hcov_fin : ∀ x_pts : Fin (2 * n) → EuclideanSpace ℝ (Fin d),
      (∀ (i : Fin (2 * n)) (j : Fin d), |x_pts i j| ≤ α_X) →
      empLpCoveringNumber 1 (u₀ / 80)
        ((fun f y ↦ f y / (c4 * Real.log n)) ''
          (truncBetaFun (c4 * Real.log n) '' interactionDNNClass Real.sigmoid K_n d dStar r L
            ((c2 + 1) * Real.log n ^ 2 * (n : ℝ) ^ tau)
            ((c1 + 1) * Real.log n ^ 2)
            (max 1 ((c1 + 1) * Real.log n ^ 2 * (n : ℝ) ^ kappa)))) x_pts ≠ ⊤)
    (hcov_le : ∀ x_pts : Fin (2 * n) → EuclideanSpace ℝ (Fin d),
      (∀ (i : Fin (2 * n)) (j : Fin d), |x_pts i j| ≤ α_X) →
      ((empLpCoveringNumber 1 (u₀ / 80)
        ((fun f y ↦ f y / (c4 * Real.log n)) ''
          (truncBetaFun (c4 * Real.log n) '' interactionDNNClass Real.sigmoid K_n d dStar r L
            ((c2 + 1) * Real.log n ^ 2 * (n : ℝ) ^ tau)
            ((c1 + 1) * Real.log n ^ 2)
            (max 1 ((c1 + 1) * Real.log n ^ 2 * (n : ℝ) ^ kappa)))) x_pts).toNat : ℝ) ≤ M_cov)
    {w0 : InteractionDNNWeights K_n d dStar r L}
    (hw0_mem : w0 ∈ goodInteractionW0 c1 c2 tau n w_tgt)
    (htraj : ∀ (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ),
      (∀ i j, |X i j| ≤ α_X) → (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i) ^ 2 ≤ c4 * Real.log n →
      let F := interactionRegEmpRisk Real.sigmoid c3 X Y
      let w : ℕ → InteractionDNNWeights K_n d dStar r L := gdIter F (1 / L_n) w0
      (∀ k ≤ t_n, ‖w k - w0‖ ≤ 0.72 * Real.log n) ∧
      (∀ k ≤ t_n,
        (∀ I (j : Fin K_n), |interactionSlice I (w k) (.outer j)| ≤ (c1 + 1) * Real.log n ^ 2) ∧
        (∀ I (l : Fin (L - 1)) (j : Fin K_n) (i : Fin r) (t : Fin (r + 1)),
          |interactionSlice I (w k) (.hidden l j i t)| ≤ (c1 + 1) * Real.log n ^ 2) ∧
        (∀ I (j : Fin K_n) (i : Fin r) (t : Fin (dStar + 1)),
          |interactionSlice I (w k) (.input j i t)| ≤
            (c2 + 1) * Real.log n ^ 2 * (n : ℝ) ^ tau)) ∧
      (∀ s < t_n, F (w (s + 1)) ≤ F (w s) - (1 / (2 * L_n)) * ‖gradient F (w s)‖ ^ 2)) :
    let β := c4 * Real.log n
    let μn := Measure.pi fun _ : Fin n ↦ P
    let E_pop := ∫ z : EuclideanSpace ℝ (Fin d) × ℝ,
      |clampedRegFn P m z.1 - truncRegFn P β z.1| ∂P
    ∫ z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
      (goodSampleZ P β n).indicator (fun z ↦
        2 * offsetEmpExcessRisk z (clampedRegFn P m)
          (interactionEstimator Real.sigmoid c3 c4 t_n (1 / L_n)
            (fun i ↦ (z i).1) (fun i ↦ (z i).2) w0)) z ∂μn ≤
      2 * (β / (n : ℝ) +
        c3 * ∑ I : {S : Finset (Fin d) // S.card = dStar},
          ∑ k : Fin K_tilde, (interactionSlice I w_tgt (.outer k)) ^ 2 +
        12 * β * E_pop +
        β ^ 2 * (u₀ + (14 * 5136 / (n : ℝ)) * M_cov * Real.exp (-(n : ℝ) * u₀ / 5136)) +
        2 * approxSup) := by
  intro β μn E_pop
  have hα0 : 0 ≤ α_X := zero_le_one.trans hα
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hlog_ge1
  have hBn_nn : 0 ≤ (c1 + 1) * Real.log n ^ 2 := zero_le_one.trans hBn_ge1
  obtain ⟨hι_ex, hw0_out, _, _⟩ := hw0_mem
  choose ι hι using hι_ex
  let aStar := interStep5AStar ι w_tgt
  have haStar_abs := interStep5AStar_abs ι w_tgt hBn_nn hw_out
  let A_n : ℝ := (c2 + 1) * Real.log n ^ 2 * (n : ℝ) ^ tau
  let B_n : ℝ := (c1 + 1) * Real.log n ^ 2
  let C_n : ℝ := max 1 ((c1 + 1) * Real.log n ^ 2 * (n : ℝ) ^ kappa)
  let S_w : Set (InteractionDNNWeights K_n d dStar r L) :=
    {w | (∀ I : {S : Finset (Fin d) // S.card = dStar},
        ∑ j : Fin K_n, |interactionSlice I w (.outer j)| ≤ C_n) ∧
      (∀ (I : {S : Finset (Fin d) // S.card = dStar})
        (l : Fin (L - 1)) (k' : Fin K_n) (i : Fin r) (j : Fin r),
        |interactionSlice I w (.hidden l k' i j.succ)| ≤ B_n) ∧
      (∀ (I : {S : Finset (Fin d) // S.card = dStar})
        (k' : Fin K_n) (i : Fin r) (j : Fin dStar),
        |interactionSlice I w (.input k' i j.succ)| ≤ A_n)}
  have hclass_eq : interactionDNNClass Real.sigmoid K_n d dStar r L A_n B_n C_n =
      interactionDNN Real.sigmoid '' S_w := by
    ext f
    rw [mem_interactionDNNClass_iff]
    simp only [mem_image, S_w, mem_ofPred_eq]
    constructor
    · rintro ⟨w, rfl, h1, h2, h3⟩; exact ⟨w, ⟨h1, h2, h3⟩, rfl⟩
    · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩; exact ⟨w, rfl, h1, h2, h3⟩
  let ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
    truncBetaFun β '' interactionDNNClass Real.sigmoid K_n d dStar r L A_n B_n C_n
  have hℱ_meas : ∀ f ∈ ℱ, Measurable f := by
    rintro _ ⟨_, ⟨w, rfl, _⟩, rfl⟩
    exact (continuous_truncBeta β).measurable.comp
      (contDiff_interactionDNN_x contDiff_sigmoid_top w).continuous.measurable
  have hℱ_bdd : ∀ f ∈ ℱ, ∀ x : XBox d α_X, |f x.1| ≤ β := by
    rintro _ ⟨_, _, rfl⟩ x; exact abs_truncBetaFun_le hβ_pos.le _ x.1
  have hℱ_dense : HasCountablePointwiseDense ((fun f (x : XBox d α_X) ↦ f x.1 / β) '' ℱ) := by
    have himg : ((fun f (x : XBox d α_X) ↦ f x.1 / β) '' ℱ) =
        (fun h (x : XBox d α_X) ↦ h x.1) ''
          ((fun f y ↦ f y / β) ''
            (truncBetaFun β '' (interactionDNN Real.sigmoid '' S_w))) := by
      ext h
      simp only [ℱ, hclass_eq, mem_image]
      constructor
      · rintro ⟨f, ⟨g, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
        exact ⟨fun y ↦ truncBetaFun β (interactionDNN Real.sigmoid w) y / β,
          ⟨truncBetaFun β (interactionDNN Real.sigmoid w), ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨g, ⟨f, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        exact ⟨truncBetaFun β (interactionDNN Real.sigmoid w), ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
    rw [himg]
    exact hasCountablePointwiseDense_pullback_val
      (hasCountablePointwiseDense_div_beta_truncBetaFun_interactionDNN continuous_sigmoid β S_w)
  have hcov_fin_box : ∀ w_pts : Fin (2 * n) → XBox d α_X,
      empLpCoveringNumber 1 (u₀ / 80) ((fun f (x : XBox d α_X) ↦ f x.1 / β) '' ℱ) w_pts ≠ ⊤ := by
    intro w_pts
    have himg : ((fun f (x : XBox d α_X) ↦ f x.1 / β) '' ℱ) =
        (fun h (x : XBox d α_X) ↦ h x.1) '' ((fun f y ↦ f y / β) '' ℱ) := by
      ext h; simp only [mem_image]; constructor
      · rintro ⟨f, hf, rfl⟩; exact ⟨fun y ↦ f y / β, ⟨f, hf, rfl⟩, rfl⟩
      · rintro ⟨g, ⟨f, hf, rfl⟩, rfl⟩; exact ⟨f, hf, rfl⟩
    rw [himg]
    exact ne_of_lt ((empLpCoveringNumber_pullback_val_le _ w_pts).trans_lt
      (lt_top_iff_ne_top.mpr (hcov_fin (fun i ↦ (w_pts i).1) fun i j ↦ (w_pts i).2 j)))
  have hcov_le_box : ∀ w_pts : Fin (2 * n) → XBox d α_X,
      ((empLpCoveringNumber 1 (u₀ / 80)
        ((fun f (x : XBox d α_X) ↦ f x.1 / β) '' ℱ) w_pts).toNat : ℝ) ≤ M_cov := by
    intro w_pts
    have himg : ((fun f (x : XBox d α_X) ↦ f x.1 / β) '' ℱ) =
        (fun h (x : XBox d α_X) ↦ h x.1) '' ((fun f y ↦ f y / β) '' ℱ) := by
      ext h; simp only [mem_image]; constructor
      · rintro ⟨f, hf, rfl⟩; exact ⟨fun y ↦ f y / β, ⟨f, hf, rfl⟩, rfl⟩
      · rintro ⟨g, ⟨f, hf, rfl⟩, rfl⟩; exact ⟨f, hf, rfl⟩
    rw [himg]
    have hfin_up := hcov_fin (fun i ↦ (w_pts i).1) fun i j ↦ (w_pts i).2 j
    have hle_up := hcov_le (fun i ↦ (w_pts i).1) fun i j ↦ (w_pts i).2 j
    have hto : (empLpCoveringNumber 1 (u₀ / 80)
          ((fun h (x : XBox d α_X) ↦ h x.1) '' ((fun f y ↦ f y / β) '' ℱ)) w_pts).toNat ≤
        (empLpCoveringNumber 1 (u₀ / 80) ((fun f y ↦ f y / β) '' ℱ)
          (fun i ↦ (w_pts i).1)).toNat :=
      ENat.toNat_le_of_le_natCast (by
        rw [ENat.natCast_toNat hfin_up]; exact empLpCoveringNumber_pullback_val_le _ w_pts)
    exact (Nat.cast_le.mpr hto).trans hle_up
  let gmap : EuclideanSpace ℝ (Fin d) × ℝ → XBox d α_X × ℝ :=
    fun z ↦ (toXBox hα0 z.1, truncBeta β z.2 / β)
  let P_div : Measure (XBox d α_X × ℝ) := P.map gmap
  let m_div : XBox d α_X → ℝ := fun u ↦ truncRegFn P β u.1 / β
  let Ω_div : Set (Fin n → XBox d α_X × ℝ) :=
    {u_div | (n : ℝ)⁻¹ * ∑ i : Fin n, (β * (u_div i).2) ^ 2 ≤ β}
  have hΩ_meas : MeasurableSet Ω_div :=
    isClosed_le (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_const.mul (continuous_snd.comp (continuous_apply i))).pow 2)) continuous_const
      |>.measurableSet
  let w_step := interStep5WStep (K_n := K_n) (d := d) (dStar := dStar) (r := r) (L := L)
    (n := n) (t_n := t_n) c3 α_X β L_n w0
  let g_div := interStep5GDiv (K_n := K_n) (d := d) (dStar := dStar)
    (r := r) (L := L) (n := n) c3 α_X β L_n w0 aStar t_n
  have hrepl_cont : Continuous (fun w : InteractionDNNWeights K_n d dStar r L ↦
      replaceOuter interactionOuterMask w aStar) := by
    have hpi : Continuous (fun (w : InteractionDNNWeights K_n d dStar r L)
        (idx : InteractionDNNIdx K_n d dStar r L) ↦
        if interactionOuterMask idx then aStar idx else w idx) := by
      refine continuous_pi fun ⟨I, idx⟩ ↦ ?_
      cases idx with
      | outer k =>
        simp only [interactionOuterMask_mk, parallelOuterMask_outer, ↓reduceIte]
        exact continuous_const
      | input k i j =>
        simp only [interactionOuterMask_mk, parallelOuterMask_input, Bool.false_eq_true, ↓reduceIte]
        exact (EuclideanSpace.proj (𝕜 := ℝ) (InteractionDNNIdx.mk I (.input k i j))).continuous
      | hidden l k i j =>
        simp only [interactionOuterMask_mk, parallelOuterMask_hidden, Bool.false_eq_true,
          ↓reduceIte]
        exact (EuclideanSpace.proj (𝕜 := ℝ)
          (InteractionDNNIdx.mk I (.hidden l k i j))).continuous
    have hcomp : Continuous (fun w : InteractionDNNWeights K_n d dStar r L ↦
        (EuclideanSpace.equiv (InteractionDNNIdx K_n d dStar r L) ℝ).symm fun idx ↦
          if interactionOuterMask idx then aStar idx else w idx) :=
      (EuclideanSpace.equiv (InteractionDNNIdx K_n d dStar r L) ℝ).symm.continuous.comp hpi
    simpa only [replaceOuter_def] using hcomp
  have hg_joint : ∀ s : Fin t_n,
      Measurable (fun p : (Fin n → XBox d α_X × ℝ) × XBox d α_X ↦ g_div s p.1 p.2.1) := by
    intro s
    have hw_cont : Continuous (fun p : (Fin n → XBox d α_X × ℝ) × XBox d α_X ↦
        w_step s p.1) := by
      have hdata : Continuous (fun u_div : Fin n → XBox d α_X × ℝ ↦
          ((fun i ↦ ((u_div i).1.1, β * (u_div i).2)), w0)) :=
        (continuous_pi fun i ↦ (continuous_subtype_val.comp (continuous_fst.comp
          (continuous_apply i))).prodMk
          (continuous_const.mul (continuous_snd.comp (continuous_apply i)))).prodMk
          continuous_const
      have hcomp := (continuous_gdIter_interactionRegEmpRisk_uncurry (contDiff_sigmoid_all 1) c3
        (1 / L_n) s.1).comp hdata
      exact hcomp.comp continuous_fst
    have hnet : Continuous (fun p : (Fin n → XBox d α_X × ℝ) × XBox d α_X ↦
        interactionDNN Real.sigmoid
          (replaceOuter interactionOuterMask (w_step s p.1) aStar) p.2.1) := by
      have hcomp := (contDiff_interactionDNN_uncurry contDiff_sigmoid_top).continuous.comp
        ((hrepl_cont.comp hw_cont).prodMk (continuous_subtype_val.comp continuous_snd))
      exact hcomp
    exact ((continuous_truncBeta β).comp hnet).measurable
  have hg_mem : ∀ u_div ∈ Ω_div, ∀ s : Fin t_n, g_div s u_div ∈ ℱ := by
    intro u_div hu_div s
    obtain ⟨_, hbox, _⟩ := htraj (fun i ↦ (u_div i).1.1) (fun i ↦ β * (u_div i).2)
      (fun i j ↦ (u_div i).1.2 j) hu_div
    obtain ⟨_, hhid, hin⟩ := hbox s.1 s.2.le
    refine ⟨_, ⟨replaceOuter interactionOuterMask (w_step s u_div) aStar, rfl, fun I ↦ ?_,
      fun I l k' i j ↦ by
        simp only [interactionSlice_apply, replaceOuter_apply, interactionOuterMask_mk,
          parallelOuterMask_hidden, Bool.false_eq_true, ↓reduceIte]
        exact hhid I l k' i j.succ,
      fun I k' i j ↦ by
        simp only [interactionSlice_apply, replaceOuter_apply, interactionOuterMask_mk,
          parallelOuterMask_input, Bool.false_eq_true, ↓reduceIte]
        exact hin I k' i j.succ⟩, rfl⟩
    calc ∑ j : Fin K_n, |interactionSlice I
            (replaceOuter interactionOuterMask (w_step s u_div) aStar) (.outer j)|
        = ∑ j : Fin K_n, |interactionSlice I aStar (.outer j)| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [interactionSlice_apply, replaceOuter_apply, interactionOuterMask_mk,
            parallelOuterMask_outer, ↓reduceIte]
      _ ≤ ∑ _j : Fin K_n, (c1 + 1) * Real.log n ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ haStar_abs I j
      _ = (K_n : ℝ) * ((c1 + 1) * Real.log n ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ kappa * ((c1 + 1) * Real.log n ^ 2) :=
          mul_le_mul_of_nonneg_right hKn_le hBn_nn
      _ = (c1 + 1) * Real.log n ^ 2 * (n : ℝ) ^ kappa := by ring
      _ ≤ C_n := le_max_right _ _
  let hne : (Finset.univ : Finset (Fin t_n)).Nonempty := ⟨⟨0, ht⟩, Finset.mem_univ _⟩
  let supTerm := interStep5SupTerm (n := n) P c3 α_X β L_n hα0
    w0 aStar t_n ht
  let W_sup (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
    (goodSampleZ P β n).indicator supTerm z
  have hY_div : ∀ᵐ w ∂P_div, |w.2| ≤ 1 := by
    refine (ae_map_iff ((measurable_toXBox hα0).comp measurable_fst |>.prodMk
        (((measurable_truncBeta β).comp measurable_snd).div_const β)).aemeasurable
      (isClosed_le (continuous_abs.comp continuous_snd) continuous_const).measurableSet).mpr
      (ae_of_all P fun z ↦ ?_)
    change |truncBeta β z.2 / β| ≤ 1
    rw [abs_div, abs_of_pos hβ_pos]
    exact (div_le_one hβ_pos).mpr (abs_truncBeta_le hβ_pos.le z.2)
  have hm_div_meas : Measurable m_div :=
    ((measurable_truncRegFn P β).comp measurable_subtype_coe).div_const β
  have hm_div_bdd : ∀ u : XBox d α_X, |m_div u| ≤ 1 := fun u ↦ by
    dsimp [m_div]; rw [abs_div, abs_of_pos hβ_pos]
    exact (div_le_one hβ_pos).mpr (abs_truncRegFn_le P hβ_pos.le u.1)
  have hPdiv_prob : IsProbabilityMeasure P_div :=
    (Measure.isProbabilityMeasure_map_iff ((measurable_toXBox hα0).comp measurable_fst |>.prodMk
      (((measurable_truncBeta β).comp measurable_snd).div_const β)).aemeasurable).mpr
      inferInstance
  have hm_gmap_pi : Measurable (fun (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (i : Fin n) ↦
      gmap (z i)) :=
    measurable_pi_iff.mpr fun i ↦ ((measurable_toXBox hα0).comp measurable_fst |>.prodMk
      (((measurable_truncBeta β).comp measurable_snd).div_const β)).comp (measurable_pi_apply i)
  have hW_sup_int : Integrable W_sup μn := by
    have hterm_meas (s : Fin t_n) : Measurable (fun u_div : Fin n → XBox d α_X × ℝ ↦
        max 0 (offsetEmpExcessRisk u_div m_div (fun u ↦ g_div s u_div u.1 / β) -
          2 * offsetPopExcessRisk P_div m_div (fun u ↦ g_div s u_div u.1 / β))) := by
      refine measurable_const.max (Measurable.sub ?_ (measurable_const.mul ?_))
      · simp_rw [offsetEmpExcessRisk_eq_inv_mul_sum, offsetExcessLoss_apply]
        refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
        have hg_i := (hg_joint s).comp
          (measurable_id.prodMk (measurable_fst.comp (measurable_pi_apply i)))
        exact (((hg_i.div_const β).sub
            (measurable_snd.comp (measurable_pi_apply i))).pow_const 2).sub
          (((hm_div_meas.comp (measurable_fst.comp (measurable_pi_apply i))).sub
            (measurable_snd.comp (measurable_pi_apply i))).pow_const 2)
      · have hΦ : Measurable (fun p : (Fin n → XBox d α_X × ℝ) × (XBox d α_X × ℝ) ↦
            (g_div s p.1 p.2.1.1 / β - p.2.2) ^ 2 - (m_div p.2.1 - p.2.2) ^ 2) :=
          ((((hg_joint s).comp
            (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).div_const β).sub
            (measurable_snd.comp measurable_snd)).pow_const 2 |>.sub
            (((hm_div_meas.comp (measurable_fst.comp measurable_snd)).sub
              (measurable_snd.comp measurable_snd)).pow_const 2)
        simpa only [offsetPopExcessRisk_def, offsetExcessLoss_apply] using
          hΦ.stronglyMeasurable.integral_prod_right'.measurable
    have hsup_meas : Measurable supTerm := by
      let f_s (s : Fin t_n) (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
        max 0 (offsetEmpExcessRisk (fun i ↦ gmap (z i)) m_div
            (fun u ↦ g_div s (fun i ↦ gmap (z i)) u.1 / β) -
          2 * offsetPopExcessRisk P_div m_div (fun u ↦ g_div s (fun i ↦ gmap (z i)) u.1 / β))
      change Measurable (fun z ↦ Finset.univ.sup' hne (fun s ↦ f_s s z))
      have hf_meas (s : Fin t_n) : Measurable (f_s s) := (hterm_meas s).comp hm_gmap_pi
      classical
      have hfold : ∀ (T : Finset (Fin t_n)) (hT : T.Nonempty),
          Measurable (fun z ↦ T.sup' hT (fun s ↦ f_s s z)) := by
        intro T hT
        induction T using Finset.induction_on with
        | empty => exact absurd hT Finset.not_nonempty_empty
        | @insert a T' ha ih =>
          by_cases hT' : T'.Nonempty
          · simp_rw [Finset.sup'_insert hT']
            exact (hf_meas a).max (ih hT')
          · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hT'
            simpa using hf_meas a
      exact hfold Finset.univ hne
    refine Integrable.of_bound
      (hsup_meas.indicator (measurableSet_goodSampleZ P β n)).aestronglyMeasurable
      24 (ae_of_all μn fun z ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp [W_sup]
    by_cases hz : z ∈ goodSampleZ P β n
    · rw [Set.indicator_of_mem hz]
      have hz_div_bd : ∀ i : Fin n, |(gmap (z i)).2| ≤ 1 := fun i ↦ by
        change |truncBeta β (z i).2 / β| ≤ 1
        rw [abs_div, abs_of_pos hβ_pos]
        exact (div_le_one hβ_pos).mpr (abs_truncBeta_le hβ_pos.le (z i).2)
      have hle_24 (s : Fin t_n) :
          0 ≤ max 0 (offsetEmpExcessRisk (fun i ↦ gmap (z i)) m_div
            (fun u ↦ g_div s (fun i ↦ gmap (z i)) u.1 / β) -
            2 * offsetPopExcessRisk P_div m_div
              (fun u ↦ g_div s (fun i ↦ gmap (z i)) u.1 / β)) ∧
          max 0 (offsetEmpExcessRisk (fun i ↦ gmap (z i)) m_div
            (fun u ↦ g_div s (fun i ↦ gmap (z i)) u.1 / β) -
            2 * offsetPopExcessRisk P_div m_div
              (fun u ↦ g_div s (fun i ↦ gmap (z i)) u.1 / β)) ≤ 24 := by
        have hgs_meas : Measurable (fun u : XBox d α_X ↦
            g_div s (fun i ↦ gmap (z i)) u.1 / β) := by
          have hg := (hg_joint s).comp
            ((measurable_const (a := fun i ↦ gmap (z i))).prodMk measurable_id)
          exact hg.div_const β
        have hgs_bdd : ∀ u : XBox d α_X, |g_div s (fun i ↦ gmap (z i)) u.1 / β| ≤ 1 :=
          fun u ↦ by
            dsimp only [g_div]; rw [interStep5GDiv_def, abs_div, abs_of_pos hβ_pos]
            exact (div_le_one hβ_pos).mpr (abs_truncBetaFun_le hβ_pos.le _ u.1)
        have hpop_8 : |offsetPopExcessRisk P_div m_div
            (fun u ↦ g_div s (fun i ↦ gmap (z i)) u.1 / β)| ≤ 8 := by
          have hint := integrable_offsetExcessLoss P_div (B := 1) hY_div hm_div_meas hm_div_bdd
            hgs_meas hgs_bdd
          rw [offsetPopExcessRisk_def, ← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans ?_
          refine (integral_mono_ae hint.norm (integrable_const (8 : ℝ))
            (hY_div.mono fun w hw ↦ ?_)).trans_eq ?_
          · simpa [Real.norm_eq_abs] using
              (abs_offsetExcessLoss_le
                (g := fun u : XBox d α_X ↦ g_div s (fun i ↦ gmap (z i)) u.1 / β)
                (hm_div_bdd w.1) (hgs_bdd w.1) hw).2
          · rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
        have hemp_8 : |offsetEmpExcessRisk (fun i ↦ gmap (z i)) m_div
            (fun u ↦ g_div s (fun i ↦ gmap (z i)) u.1 / β)| ≤ 8 := by
          have hn0 : n ≠ 0 := by omega
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          rw [offsetEmpExcessRisk_of_ne_zero hn0, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
          calc (n : ℝ)⁻¹ * |∑ i : Fin n, offsetExcessLoss m_div
                (fun u ↦ g_div s (fun i ↦ gmap (z i)) u.1 / β) (gmap (z i))|
              ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |offsetExcessLoss m_div
                  (fun u ↦ g_div s (fun i ↦ gmap (z i)) u.1 / β) (gmap (z i))| :=
                mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
            _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (8 : ℝ) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
                  simpa using (abs_offsetExcessLoss_le
                    (g := fun u : XBox d α_X ↦ g_div s (fun i ↦ gmap (z i)) u.1 / β)
                    (hm_div_bdd (gmap (z i)).1) (hgs_bdd (gmap (z i)).1) (hz_div_bd i)).2)
                  (inv_nonneg.mpr hn_pos.le)
            _ = 8 := by simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']
        have hsub : |offsetEmpExcessRisk (fun i ↦ gmap (z i)) m_div
            (fun u ↦ g_div s (fun i ↦ gmap (z i)) u.1 / β) -
            2 * offsetPopExcessRisk P_div m_div
              (fun u ↦ g_div s (fun i ↦ gmap (z i)) u.1 / β)| ≤ 24 :=
          (abs_sub _ _).trans (by
            rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]; linarith only [hpop_8, hemp_8])
        exact ⟨le_max_left _ _, max_le (by norm_num) ((le_abs_self _).trans hsub)⟩
      have hnn : 0 ≤ supTerm z := by
        dsimp only [supTerm]; rw [interStep5SupTerm_def]; dsimp only
        refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (⟨0, ht⟩ : Fin t_n)))
        exact (hle_24 ⟨0, ht⟩).1
      rw [abs_of_nonneg hnn]
      dsimp only [supTerm]; rw [interStep5SupTerm_def]; dsimp only
      exact Finset.sup'_le hne _ fun s _ ↦ (hle_24 s).2
    · rw [Set.indicator_of_notMem hz, abs_zero]; norm_num
  have hW_sup_le : ∀ᵐ z ∂μn,
      W_sup z ≤ let z_div : Fin n → XBox d α_X × ℝ := fun i ↦ gmap (z i)
        Ω_div.indicator (fun u_div ↦
          (Finset.univ : Finset (Fin t_n)).sup' hne fun s ↦
            max 0 (offsetEmpExcessRisk u_div m_div (fun u ↦ g_div s u_div u.1 / β) -
              2 * offsetPopExcessRisk P_div m_div (fun u ↦ g_div s u_div u.1 / β))) z_div := by
    refine ae_of_all μn fun z ↦ ?_
    dsimp only [W_sup, supTerm]
    by_cases hz : z ∈ goodSampleZ P β n
    · have hz_div_mem : (fun i ↦ gmap (z i)) ∈ Ω_div := by
        dsimp [Ω_div, gmap]
        have heq : (∑ i : Fin n, (β * (truncBeta β (z i).2 / β)) ^ 2) =
            ∑ i : Fin n, (z i).2 ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_div_cancel₀ _ hβ_pos.ne', truncBeta_eq_self (hz.2.1 i)]
        rw [heq]; exact hz.1
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz_div_mem, interStep5SupTerm_def]
    · rw [Set.indicator_of_notMem hz]
      refine Set.indicator_nonneg (fun u_div _ ↦ le_trans ?_
        (Finset.le_sup' _ (Finset.mem_univ (⟨0, ht⟩ : Fin t_n)))) _
      exact le_max_left (0 : ℝ) _
  have hcov_sup := integral_posPart_emp_sub_two_pop_le_of_covering hn ht P hα0 hβ_pos hsupp
    hℱ_meas hℱ_bdd hℱ_dense hu₀ hM_cov hcov_fin_box hcov_le_box hΩ_meas hg_joint hg_mem
    hW_sup_int hW_sup_le
  let E_emp (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
    (n : ℝ)⁻¹ * ∑ i : Fin n, |clampedRegFn P m (z i).1 - truncRegFn P β (z i).1|
  have hpt_good : ∀ z ∈ goodSampleZ P β n,
      offsetEmpExcessRisk z (clampedRegFn P m)
        (interactionEstimator Real.sigmoid c3 c4 t_n (1 / L_n)
          (fun i ↦ (z i).1) (fun i ↦ (z i).2) w0) ≤
      β / (n : ℝ) +
        c3 * ∑ I : {S : Finset (Fin d) // S.card = dStar},
          ∑ k : Fin K_tilde, (interactionSlice I w_tgt (.outer k)) ^ 2 +
        4 * β * E_emp z + β ^ 2 * W_sup z + 8 * β * E_pop + 2 * approxSup :=
    fun z hz ↦ interaction_step5_pt_good_le hn P hc3 hα0 hsupp hsupp_box hlog_ge1 hL_pos hc3L ht
      hpl_pow hm_meas hm_clamped_bdd hw_pert_bdd approxSup happrox_sup_ge hι hw0_out
      (fun X Y hX hY ↦ ⟨(htraj X Y hX hY).1, (htraj X Y hX hY).2.2⟩) hz
  have hmc_meas : Measurable (clampedRegFn P m) := measurable_clampedRegFn P hm_meas
  have hLHS_int : Integrable (fun z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      (goodSampleZ P β n).indicator (fun z ↦ 2 * offsetEmpExcessRisk z (clampedRegFn P m)
        (interactionEstimator Real.sigmoid c3 c4 t_n (1 / L_n) (fun i ↦ (z i).1)
          (fun i ↦ (z i).2) w0)) z) μn := by
    have hest_joint : Measurable (fun z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
        offsetEmpExcessRisk z (clampedRegFn P m)
          (interactionEstimator Real.sigmoid c3 c4 t_n (1 / L_n)
            (fun i ↦ (z i).1) (fun i ↦ (z i).2) w0)) := by
      simp_rw [offsetEmpExcessRisk_eq_inv_mul_sum, offsetExcessLoss_apply]
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
      have hg_i : Measurable (fun z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
          interactionEstimator Real.sigmoid c3 c4 t_n (1 / L_n)
            (fun j ↦ (z j).1) (fun j ↦ (z j).2) w0 (z i).1) := by
        let ψ_i : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) →
            ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × InteractionDNNWeights K_n d dStar r L) ×
              EuclideanSpace ℝ (Fin d) :=
          fun z ↦ ((z, w0), (z i).1)
        have hψ_i : Continuous ψ_i :=
          (continuous_id.prodMk continuous_const).prodMk
            (continuous_fst.comp (continuous_apply i))
        have hcomp := (continuous_interactionEstimator_uncurry (contDiff_sigmoid_all 1) c3 c4 t_n
          (1 / L_n)).comp hψ_i
        exact hcomp.measurable
      have hm_i : Measurable (fun z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
          clampedRegFn P m (z i).1) :=
        hmc_meas.comp (continuous_fst.comp (continuous_apply i)).measurable
      have hy_i : Measurable (fun z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦ (z i).2) :=
        (continuous_snd.comp (continuous_apply i)).measurable
      exact ((hg_i.sub hy_i).pow_const 2).sub ((hm_i.sub hy_i).pow_const 2)
    refine Integrable.of_bound
      ((measurable_const.mul hest_joint).indicator (measurableSet_goodSampleZ P β n)
        |>.aestronglyMeasurable)
      (16 * β ^ 2) (ae_of_all μn fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases hz : z ∈ goodSampleZ P β n
    · rw [Set.indicator_of_mem hz, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      have hn0 : n ≠ 0 := by omega
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hemp8 : |offsetEmpExcessRisk z (clampedRegFn P m)
          (interactionEstimator Real.sigmoid c3 c4 t_n (1 / L_n)
            (fun i ↦ (z i).1) (fun i ↦ (z i).2) w0)| ≤ 8 * β ^ 2 := by
        rw [offsetEmpExcessRisk_of_ne_zero hn0, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
        calc (n : ℝ)⁻¹ * |∑ i : Fin n, offsetExcessLoss (clampedRegFn P m)
              (interactionEstimator Real.sigmoid c3 c4 t_n (1 / L_n)
                (fun i ↦ (z i).1) (fun i ↦ (z i).2) w0) (z i)|
            ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |offsetExcessLoss (clampedRegFn P m)
                (interactionEstimator Real.sigmoid c3 c4 t_n (1 / L_n)
                  (fun i ↦ (z i).1) (fun i ↦ (z i).2) w0) (z i)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
          _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (8 * β ^ 2) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hn_pos.le)
          _ = 8 * β ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']
        · have h1 := hm_clamped_bdd (z i).1
          have h2 := abs_interactionEstimator_le Real.sigmoid (c3 := c3) hc4.le hn t_n (1 / L_n)
            (fun i ↦ (z i).1) (fun i ↦ (z i).2) w0 (z i).1
          have h3 := hz.2.1 i
          have hd1 : |interactionEstimator Real.sigmoid c3 c4 t_n (1 / L_n)
              (fun i ↦ (z i).1) (fun i ↦ (z i).2) w0 (z i).1 - (z i).2| ≤ 2 * β :=
            (abs_sub _ _).trans (by linarith only [h2, h3])
          have hd2 : |clampedRegFn P m (z i).1 - (z i).2| ≤ 2 * β :=
            (abs_sub _ _).trans (by linarith only [h1, h3])
          have hs1 : (interactionEstimator Real.sigmoid c3 c4 t_n (1 / L_n)
              (fun i ↦ (z i).1) (fun i ↦ (z i).2) w0 (z i).1 - (z i).2) ^ 2 ≤ 4 * β ^ 2 := by
            rw [← sq_abs]
            exact ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hd1).trans_eq (by ring)
          have hs2 : (clampedRegFn P m (z i).1 - (z i).2) ^ 2 ≤ 4 * β ^ 2 := by
            rw [← sq_abs]
            exact ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hd2).trans_eq (by ring)
          rw [offsetExcessLoss_apply]
          refine (abs_sub _ _).trans ?_
          rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
          linarith only [hs1, hs2]
      linarith only [hemp8]
    · rw [Set.indicator_of_notMem hz, abs_zero]; positivity
  have hE_emp_int : Integrable E_emp μn := by
    have hf : Integrable (fun w : EuclideanSpace ℝ (Fin d) × ℝ ↦
        |clampedRegFn P m w.1 - truncRegFn P β w.1|) P :=
      Integrable.of_bound (continuous_abs.measurable.comp
        ((hmc_meas.sub (measurable_truncRegFn P β)).comp measurable_fst)).aestronglyMeasurable
        (2 * β) (ae_of_all P fun w ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          exact ((abs_sub _ _).trans (add_le_add (hm_clamped_bdd w.1)
            (abs_truncRegFn_le P hβ_pos.le w.1))).trans_eq (two_mul β).symm)
    have hsum : ∀ s : Finset (Fin n),
        Integrable (fun z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
          ∑ i ∈ s, |clampedRegFn P m (z i).1 - truncRegFn P β (z i).1|) μn := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((measurePreserving_eval (fun _ : Fin n ↦ P) a).integrable_comp_of_integrable
          hf).add ih
    exact (hsum Finset.univ).const_mul _
  let C_const : ℝ := β / (n : ℝ) +
    c3 * ∑ I : {S : Finset (Fin d) // S.card = dStar},
      ∑ k : Fin K_tilde, (interactionSlice I w_tgt (.outer k)) ^ 2 +
    8 * β * E_pop + 2 * approxSup
  have hC_const_nn : 0 ≤ C_const := by
    have h1 : 0 ≤ c3 * ∑ I : {S : Finset (Fin d) // S.card = dStar},
        ∑ k : Fin K_tilde, (interactionSlice I w_tgt (.outer k)) ^ 2 :=
      mul_nonneg hc3.le
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h2 : 0 ≤ 8 * β * E_pop := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ abs_nonneg _)
    dsimp [C_const]; positivity
  let RHS (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
    2 * C_const + 8 * β * E_emp z + 2 * β ^ 2 * W_sup z
  have hRHS_int : Integrable RHS μn :=
    ((integrable_const (2 * C_const)).add (hE_emp_int.const_mul (8 * β))).add
      (hW_sup_int.const_mul (2 * β ^ 2))
  have hmono : ∫ z, (goodSampleZ P β n).indicator (fun z ↦
        2 * offsetEmpExcessRisk z (clampedRegFn P m)
          (interactionEstimator Real.sigmoid c3 c4 t_n (1 / L_n)
            (fun i ↦ (z i).1) (fun i ↦ (z i).2) w0)) z ∂μn ≤ ∫ z, RHS z ∂μn := by
    refine integral_mono hLHS_int hRHS_int fun z ↦ ?_
    by_cases hz : z ∈ goodSampleZ P β n
    · rw [Set.indicator_of_mem hz]
      have h2 := mul_le_mul_of_nonneg_left (hpt_good z hz) zero_le_two
      refine h2.trans ?_
      dsimp [RHS, C_const]
      linarith only
    · rw [Set.indicator_of_notMem hz]
      have h2 : 0 ≤ 8 * β * E_emp z :=
        mul_nonneg (by positivity) (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      have h3 : 0 ≤ 2 * β ^ 2 * W_sup z := by
        dsimp [W_sup]; rw [Set.indicator_of_notMem hz, mul_zero]
      dsimp [RHS]; linarith only [hC_const_nn, h2, h3]
  have hE_emp_eq : ∫ z, E_emp z ∂μn = E_pop :=
    integral_emp_abs_sub_truncRegFn P hβ_pos.le hmc_meas hm_clamped_bdd hn
  have hRHS_eq : ∫ z, RHS z ∂μn =
      2 * C_const + 8 * β * E_pop + 2 * β ^ 2 * ∫ z, W_sup z ∂μn := by
    dsimp [RHS]
    have hC_int : Integrable (fun _ : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦ 2 * C_const) μn :=
      integrable_const (2 * C_const)
    have hE_int : Integrable (fun z ↦ 8 * β * E_emp z) μn := hE_emp_int.const_mul (8 * β)
    have hadd1 : Integrable (fun z ↦ 2 * C_const + 8 * β * E_emp z) μn := hC_int.add hE_int
    have hadd2 : Integrable (fun z ↦ 2 * β ^ 2 * W_sup z) μn :=
      hW_sup_int.const_mul (2 * β ^ 2)
    rw [integral_add hadd1 hadd2, integral_add hC_int hE_int, integral_const, smul_eq_mul,
      probReal_univ, one_mul, integral_const_mul, hE_emp_eq, integral_const_mul]
  refine hmono.trans (hRHS_eq.le.trans ?_)
  dsimp [C_const]
  have hcov_mul := mul_le_mul_of_nonneg_left hcov_sup (mul_nonneg zero_le_two (sq_nonneg β))
  linarith only [hcov_mul]

/-- Joint integrability of the `L_2` estimation error of `interactionEstimator` under a support
bound `∀ x ∈ (P.map Prod.fst).support, |m x| ≤ M_m`. -/
theorem integrable_interactionEstimator_l2_error_support {d dStar r L K n : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
    (μW : Measure (InteractionDNNWeights K d dStar r L)) [IsProbabilityMeasure μW]
    {c3 c4 : ℝ} (t : ℕ) (lam : ℝ) {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm_meas : Measurable m)
    (hm_bdd : ∃ M_m : ℝ, ∀ x ∈ (P.map (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → _)).support,
      |m x| ≤ M_m) :
    let μn := Measure.pi fun _ : Fin n ↦ P
    Integrable (fun p : InteractionDNNWeights K d dStar r L ×
        (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
      ∫ x : EuclideanSpace ℝ (Fin d),
        (interactionEstimator Real.sigmoid c3 c4 t lam (fun i ↦ (p.2 i).1)
          (fun i ↦ (p.2 i).2) p.1 x - m x) ^ 2 ∂(P.map Prod.fst)) (μW.prod μn) := by
  intro μn
  obtain ⟨M_m, hM_m⟩ := hm_bdd
  have hbase := integrable_interactionEstimator_l2_error (contDiff_sigmoid_all 1) (n := n)
    c3 c4 t lam P μW (measurable_clampedRegFn P hm_meas) ⟨max M_m 0, abs_clampedRegFn_le P hM_m⟩
  refine hbase.congr (ae_of_all _ fun p ↦ integral_congr_ae ?_)
  filter_upwards [clampedRegFn_ae_eq P m] with x hx
  rw [hx]

end InteractionStep5

end Papers.arxiv_2210_01443

end
