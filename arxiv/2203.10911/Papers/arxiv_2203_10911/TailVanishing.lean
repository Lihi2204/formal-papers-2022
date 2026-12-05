module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberta Filippucci, Marius Ghergu, "Higher
   order evolution inequalities with nonlinear convolution terms", arXiv:2203.10911v1,
   https://arxiv.org/abs/2203.10911v1, DOI: https://doi.org/10.1016/j.na.2022.112881. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10911.CapacityBounds

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Global $L^2$ Tail-Vanishing and Zero Extraction

Global $L^2$-boundedness tail-vanishing along dyadic radius sequences and almost-everywhere
zero extraction from vanishing localized mass for R. Filippucci and M. Ghergu, *Higher order
evolution inequalities with nonlinear convolution terms* (`arXiv:2203.10911`,
`Hyperbolic_inequalities.tex`).

## Main declarations

* `Papers.«arxiv-2203.10911».tendsto_localizedMass_tail_zero_of_bdd`: $L^2$ tail-vanishing on
  `(R_j^γ, 2 R_j^γ)` and on the spatial annulus `closedBall 0 (2 R_j) \ ball 0 R_j` under uniform
  $L^2$ boundedness.
* `Papers.«arxiv-2203.10911».ae_eq_zero_of_tendsto_localizedMass_zero`: extraction of `u = 0`
  almost everywhere on `ℝ^N × (0, ∞)` from vanishing localized $L^2$ mass.

## Source correspondence

Anchored to `Hyperbolic_inequalities.tex`:

* `\eqref{eqeq}`, `\eqref{eqj3}`, and zero extraction (Section 2, lines 594–619; Section 4,
  lines 924–951):
  `Papers.«arxiv-2203.10911».tendsto_localizedMass_tail_zero_of_bdd`,
  `Papers.«arxiv-2203.10911».ae_eq_zero_of_tendsto_localizedMass_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2203_10911

open Filter MeasureTheory Metric Set
open scoped ContDiff Distributions ENNReal Topology

/-! ### 1. Local Measure-Theory and Annulus Helpers -/

section TailHelpers

private lemma ae_swap_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} [SFinite μ] [SFinite ν] {P : α × β → Prop} (hP : ∀ᵐ pt ∂(μ.prod ν), P pt) :
    ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, P (x, y) := Measure.ae_ae_of_ae_prod
  (Measure.measurePreserving_swap.quasiMeasurePreserving.tendsto_ae.eventually hP)

private lemma prod_restrict_univ_Ioi {N : ℕ} : ((volume : Measure (EuclideanSpace ℝ (Fin N))).prod
    volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ)) =
    volume.prod (volume.restrict (Set.Ioi (0 : ℝ))) := by
  rw [← Measure.prod_restrict, Measure.restrict_univ]

private lemma aestronglyMeasurable_setIntegral_space {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {A : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hA : MeasurableSet A) (hI : I ⊆ Set.Ioi (0 : ℝ))
    (hF : AEStronglyMeasurable F ((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ)))) :
    AEStronglyMeasurable (fun t ↦ ∫ x in A, F (x, t)) (volume.restrict I) := by
  rw [prod_restrict_univ_Ioi] at hF
  have h_ind : AEStronglyMeasurable (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦ A.indicator
      (fun x ↦ F (x, pt.2)) pt.1) (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    rw [show (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦ A.indicator (fun x ↦ F (x, pt.2)) pt.1) =
        (A ×ˢ Set.univ).indicator F from funext fun pt ↦ by by_cases h : pt.1 ∈ A <;> simp [h]]
    exact hF.indicator (hA.prod MeasurableSet.univ)
  rw [← show (fun t ↦ ∫ x, A.indicator (fun x ↦ F (x, t)) x) = fun t ↦ ∫ x in A, F (x, t) from
    funext fun _ ↦ integral_indicator hA]
  exact h_ind.prod_swap.integral_prod_right'.mono_measure (Measure.restrict_mono hI le_rfl)

private lemma nontrivial_euclideanSpace_tail {N : ℕ} (hN : 1 ≤ N) :
    Nontrivial (EuclideanSpace ℝ (Fin N)) := ⟨⟨0, EuclideanSpace.single ⟨0, hN⟩ 1, fun h ↦ by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v ⟨0, hN⟩) h; simp at h0⟩⟩

private lemma integrableOn_annulus_sq_le_localizedMass_tail {N κ : ℕ} (hκ1 : 1 ≤ κ) {a R γ : ℝ}
    (hR : 0 < R) {ϱ : ℝ → ℝ} (hϱ : IsStandardRadialCutoff ϱ) {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_meas : AEStronglyMeasurable u ((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))))
    {A : Set (EuclideanSpace ℝ (Fin N))} (hA : MeasurableSet A)
    (hu_mass_int : IntegrableOn (fun t ↦
      (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR) a t) ^ 2)
      (Set.Ioo 0 (2 * R ^ γ)) volume)
    (hu_slice_int : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), Integrable (fun x ↦
      |u (x, t)| ^ (a / 2) * scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (x, t)) volume) :
    IntegrableOn (fun t ↦ (∫ x in A, |u (x, t)| ^ (a / 2) *
        scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (x, t)) ^ 2) (Set.Ioo 0 (2 * R ^ γ)) volume ∧
    ∫ t in Set.Ioo 0 (2 * R ^ γ), (∫ x in A, |u (x, t)| ^ (a / 2) *
        scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (x, t)) ^ 2 ≤ ∫ t in Set.Ioo 0 (2 * R ^ γ),
        (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR) a t) ^ 2 := by
  let φ := scaledSpaceTimeTest (N := N) ϱ hϱ κ hκ1 R γ hR
  have hIoo_sub : Set.Ioo 0 (2 * R ^ γ) ⊆ Set.Ioi (0 : ℝ) := fun _ ht ↦ ht.1
  have h_aesm := (aestronglyMeasurable_setIntegral_space hA hIoo_sub
    ((hu_meas.norm.aemeasurable.pow_const (a / 2)).aestronglyMeasurable.mul
      φ.continuous.aestronglyMeasurable)).pow 2
  have hpt_le : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 (2 * R ^ γ))),
      (∫ x in A, |u (x, t)| ^ (a / 2) * φ (x, t)) ^ 2 ≤ (localizedMass u φ a t) ^ 2 := by
    filter_upwards [ae_mono (Measure.restrict_mono hIoo_sub le_rfl) hu_slice_int] with t ht
    refine pow_le_pow_left₀ (setIntegral_nonneg hA fun x _ ↦ mul_nonneg (Real.rpow_nonneg
      (abs_nonneg _) _) (scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ1 R γ hR (x, t))) ?_ 2
    rw [localizedMass_def]
    exact setIntegral_le_integral ht (Filter.Eventually.of_forall fun x ↦ mul_nonneg
      (Real.rpow_nonneg (abs_nonneg _) _) (scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ1 R γ hR (x, t)))
  have h_int : IntegrableOn (fun t ↦ (∫ x in A, |u (x, t)| ^ (a / 2) * φ (x, t)) ^ 2)
      (Set.Ioo 0 (2 * R ^ γ)) volume :=
    hu_mass_int.mono' h_aesm (hpt_le.mono fun _ ht ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  exact ⟨h_int, integral_mono_ae h_int hu_mass_int hpt_le⟩

end TailHelpers

/-! ### 2. Global $L^2$ Tail-Vanishing and Zero Extraction -/

section TailVanishing

private lemma tendsto_atTop_of_step {R : ℕ → ℝ} (hR0 : 0 < R 0)
    (hR_step : ∀ j, 2 * R j ≤ R (j + 1)) : Tendsto R atTop atTop := by
  have hbound : ∀ j : ℕ, (2 : ℝ) ^ j * R 0 ≤ R j := fun j ↦ by induction j with
    | zero => simp
    | succ j ih =>
      have hp : (2 : ℝ) ^ (j + 1) * R 0 = 2 * ((2 : ℝ) ^ j * R 0) := by ring
      linarith [ih, hR_step j, hp]
  exact tendsto_atTop_mono hbound
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hR0)

private lemma ennreal_sq_le_liminf_sq {g : ℕ → ℝ≥0∞} :
    (Filter.liminf g atTop) ^ (2 : ℕ) ≤ Filter.liminf (fun j ↦ (g j) ^ (2 : ℕ)) atTop := by
  rw [Filter.liminf_eq_iSup_iInf_of_nat, Filter.liminf_eq_iSup_iInf_of_nat]
  let b : ℕ → ℝ≥0∞ := fun n ↦ ⨅ j ≥ n, g j
  have h_tend : Tendsto (fun n ↦ (b n) ^ (2 : ℕ)) atTop (𝓝 ((⨆ n, b n) ^ (2 : ℕ))) :=
    (ENNReal.continuous_pow 2).continuousAt.tendsto.comp (tendsto_atTop_iSup
      fun m n hmn ↦ iInf₂_mono' fun j hj ↦ ⟨j, hmn.trans hj, le_rfl⟩)
  exact le_of_tendsto h_tend (Filter.Eventually.of_forall fun n ↦
    le_iSup_of_le n (le_iInf₂ fun j hj ↦ pow_le_pow_left' (iInf₂_le j hj) 2))

private lemma lintegral_Iinf_sq_le {N κ : ℕ} (hκ : 1 ≤ κ) {a γ M : ℝ} (hγ : 0 < γ)
    {ϱ : ℝ → ℝ} (hϱ : IsStandardRadialCutoff ϱ) {R : ℕ → ℝ} (hR : ∀ j, 0 < R j)
    (hR_tend : Tendsto R atTop atTop) {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_meas : AEStronglyMeasurable u ((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))))
    (hu_mass_int : ∀ j, IntegrableOn (fun t ↦ (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ
      (R j) γ (hR j)) a t) ^ 2) (Set.Ioo 0 (2 * R j ^ γ)) volume)
    (hu_slice_int : ∀ j, ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), Integrable (fun x ↦
      |u (x, t)| ^ (a / 2) * scaledSpaceTimeTest ϱ hϱ κ hκ (R j) γ (hR j) (x, t)) volume)
    (hM : ∀ j, ∫ t in Set.Ioo 0 (2 * R j ^ γ), (localizedMass u
      (scaledSpaceTimeTest ϱ hϱ κ hκ (R j) γ (hR j)) a t) ^ 2 ≤ M) :
    let F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ≥0∞ := fun pt ↦ ENNReal.ofReal (|u pt| ^ (a / 2))
    let Iinf : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ x, F (x, t)
    AEMeasurable Iinf (volume.restrict (Set.Ioi (0 : ℝ))) ∧
    (∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), AEMeasurable (fun x ↦ F (x, t)) volume) ∧
    ∫⁻ t in Set.Ioi (0 : ℝ), Iinf t ^ (2 : ℕ) ≤ ENNReal.ofReal M := by
  intro F Iinf
  let φ := fun j ↦ scaledSpaceTimeTest (N := N) ϱ hϱ κ hκ (R j) γ (hR j)
  have hRγ_tend : Tendsto (fun j ↦ R j ^ γ) atTop atTop := (tendsto_rpow_atTop hγ).comp hR_tend
  have hu_prod : AEStronglyMeasurable u (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    rwa [← prod_restrict_univ_Ioi]
  have hF_meas : AEMeasurable F (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    (hu_prod.norm.aemeasurable.pow_const _).ennreal_ofReal
  have hF_slice : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      AEMeasurable (fun x ↦ F (x, t)) volume :=
    hu_prod.prodMk_right.mono fun _ ht ↦ (ht.norm.aemeasurable.pow_const _).ennreal_ofReal
  refine ⟨hF_meas.lintegral_prod_left', hF_slice, ?_⟩
  have h_fatou_x : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), Iinf t ^ (2 : ℕ) ≤ Filter.liminf
      (fun j ↦ (Set.Ioo 0 (2 * R j ^ γ)).indicator
        (fun s ↦ ENNReal.ofReal ((localizedMass u (φ j) a s) ^ 2)) t) atTop := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hF_slice, ae_all_iff.mpr hu_slice_int]
      with t ht0 htF ht_int
    have hlim_x : ∀ x, F (x, t) ≤ Filter.liminf (fun j ↦ F (x, t) * ENNReal.ofReal (φ j (x, t)))
        atTop := fun x ↦ by
      have hev : ∀ᶠ j in atTop, F (x, t) * ENNReal.ofReal (φ j (x, t)) = F (x, t) := by
        filter_upwards [hR_tend.eventually_gt_atTop ‖x‖, hRγ_tend.eventually_gt_atTop t]
          with j hx ht
        dsimp only [φ]; rw [scaledSpaceTimeTest_eq_one_of_mem ϱ hϱ κ hκ (R j) γ (hR j) hx
          (by rw [abs_of_pos ht0]; exact ht), ENNReal.ofReal_one, mul_one]
      rw [(tendsto_const_nhds (x := F (x, t)) |>.congr' (hev.mono fun _ h ↦ h.symm)).liminf_eq]
    have hIinf_le : Iinf t ≤
        Filter.liminf (fun j ↦ ENNReal.ofReal (localizedMass u (φ j) a t)) atTop := by
      refine (lintegral_mono hlim_x).trans ((lintegral_liminf_le' (f := fun j x ↦
        F (x, t) * ENNReal.ofReal (φ j (x, t))) (u := atTop) fun j ↦ htF.mul ((φ j).continuous.comp
          (continuous_id.prodMk continuous_const)).measurable.ennreal_ofReal.aemeasurable).trans_eq
        ?_)
      congr 1; ext j; rw [localizedMass_def, ofReal_integral_eq_lintegral_ofReal (ht_int j)
        (Filter.Eventually.of_forall fun x ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ (R j) γ (hR j) (x, t)))]
      exact lintegral_congr fun _ ↦ by rw [ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]
    have hev_t : ∀ᶠ j in atTop, (Set.Ioo 0 (2 * R j ^ γ)).indicator (fun s ↦
        ENNReal.ofReal ((localizedMass u (φ j) a s) ^ 2)) t =
        (ENNReal.ofReal (localizedMass u (φ j) a t)) ^ (2 : ℕ) :=
      (hRγ_tend.eventually_gt_atTop t).mono fun j hjt ↦ by
        rw [indicator_of_mem (⟨ht0, by linarith [Real.rpow_pos_of_pos (hR j) γ]⟩ :
            t ∈ Set.Ioo 0 (2 * R j ^ γ)), ENNReal.ofReal_pow (localizedMass_nonneg u
            (scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ (R j) γ (hR j)) a t) 2]
    exact (pow_le_pow_left' hIinf_le 2).trans
      (ennreal_sq_le_liminf_sq.trans_eq (Filter.liminf_congr (hev_t.mono fun _ h ↦ h.symm)))
  have h_meas_ind : ∀ j, AEMeasurable (fun t ↦ (Set.Ioo 0 (2 * R j ^ γ)).indicator
      (fun s ↦ ENNReal.ofReal ((localizedMass u (φ j) a s) ^ 2)) t)
      (volume.restrict (Set.Ioi (0 : ℝ))) := fun j ↦ by
    have h2 : AEMeasurable (fun s ↦ ENNReal.ofReal ((localizedMass u (φ j) a s) ^ 2))
        (volume.restrict (Set.Ioo 0 (2 * R j ^ γ))) :=
      (hu_mass_int j).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    rw [← inter_eq_left.mpr Ioo_subset_Ioi_self, ← Measure.restrict_restrict measurableSet_Ioo]
      at h2; exact (aemeasurable_indicator_iff measurableSet_Ioo).mpr h2
  refine ((lintegral_mono_ae h_fatou_x).trans (lintegral_liminf_le' h_meas_ind)).trans
    (Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun j ↦ ?_))
  rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr Ioo_subset_Ioi_self, ← ofReal_integral_eq_lintegral_ofReal (hu_mass_int j)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]; exact ENNReal.ofReal_le_ofReal (hM j)

private lemma tendsto_spatial_annulus_zero {N κ : ℕ} (hκ : 1 ≤ κ) {a γ M : ℝ}
    {ϱ : ℝ → ℝ} (hϱ : IsStandardRadialCutoff ϱ) {R : ℕ → ℝ} (hR : ∀ j, 0 < R j)
    (hR_step : ∀ j, 2 * R j ≤ R (j + 1)) {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_meas : AEStronglyMeasurable u ((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))))
    (hu_mass_int : ∀ j, IntegrableOn (fun t ↦ (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ
      (R j) γ (hR j)) a t) ^ 2) (Set.Ioo 0 (2 * R j ^ γ)) volume)
    (hu_slice_int : ∀ j, ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), Integrable (fun x ↦
      |u (x, t)| ^ (a / 2) * scaledSpaceTimeTest ϱ hϱ κ hκ (R j) γ (hR j) (x, t)) volume)
    {Jinf : ℝ → ℝ} (hJinf_sq_int : IntegrableOn (fun t ↦ (Jinf t) ^ 2) (Set.Ioi (0 : ℝ)) volume)
    (hJinf_sq_le_M : ∫ t in Set.Ioi (0 : ℝ), (Jinf t) ^ 2 ≤ M)
    (h_ae_full : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Integrable (fun x ↦ |u (x, t)| ^ (a / 2)) volume ∧ Jinf t = ∫ x, |u (x, t)| ^ (a / 2)) :
    Tendsto (fun j ↦ ∫ t in Set.Ioo 0 (2 * R j ^ γ), (∫ x in closedBall
      (0 : EuclideanSpace ℝ (Fin N)) (2 * R j) \ ball 0 (R j), |u (x, t)| ^ (a / 2) *
      scaledSpaceTimeTest ϱ hϱ κ hκ (R j) γ (hR j) (x, t)) ^ 2) atTop (𝓝 0) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have hemp : ∀ j, closedBall (0 : EuclideanSpace ℝ (Fin 0)) (2 * R j) \ ball 0 (R j) = ∅ := by
      intro j; ext x; rw [Subsingleton.elim x 0]; simp [hR j]
    simp [hemp]
  have _ : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_tail hN_pos
  let φ := fun j ↦ scaledSpaceTimeTest (N := N) ϱ hϱ κ hκ (R j) γ (hR j)
  let c : ℕ → ℝ := fun j ↦ ∫ t in Set.Ioo 0 (2 * R j ^ γ), (∫ x in closedBall
    (0 : EuclideanSpace ℝ (Fin N)) (2 * R j) \ ball 0 (R j), |u (x, t)| ^ (a / 2) * φ j (x, t)) ^ 2
  let A : ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun j ↦ ball 0 (2 * R j) \ ball 0 (R j)
  have hA_meas : ∀ j, MeasurableSet (A j) := fun j ↦ measurableSet_ball.diff measurableSet_ball
  have hA_disj : Pairwise fun i j ↦ Disjoint (A i) (A j) := by
    intro i j hij; rw [Set.disjoint_left]; intro x hxi hxj; wlog hlt : i < j generalizing i j
    · exact this hij.symm hxj hxi (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    have hmono : Monotone R := monotone_nat_of_le_succ fun k ↦ by linarith [hR k, hR_step k]
    exact hxj.2 (mem_ball_zero_iff.mpr
      ((mem_ball_zero_iff.mp hxi.1).trans_le ((hR_step i).trans (hmono (by omega)))))
  have hsum_le : ∀ n : ℕ, ∑ j ∈ Finset.range n, c j ≤ M := fun n ↦ by
    have hterm_le : ∀ j, ∃ g : ℝ → ℝ, IntegrableOn g (Set.Ioi (0 : ℝ)) volume ∧
        c j ≤ ∫ t in Set.Ioi (0 : ℝ), g t ∧ (∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
          g t = (∫ x in A j, |u (x, t)| ^ (a / 2)) ^ 2) := fun j ↦ by
      let hj : ℝ → ℝ := fun t ↦ (∫ x in A j, |u (x, t)| ^ (a / 2)) ^ 2
      have hB_meas : MeasurableSet
          (closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R j) \ ball 0 (R j)) :=
        measurableSet_closedBall.diff measurableSet_ball
      have hIoo_sub : Set.Ioo 0 (2 * R j ^ γ) ⊆ Set.Ioi (0 : ℝ) := fun _ ht ↦ ht.1
      have hc_j_int := (integrableOn_annulus_sq_le_localizedMass_tail hκ (hR j) hϱ hu_meas hB_meas
        (hu_mass_int j) (hu_slice_int j)).1
      have hj_le : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), hj t ≤ (Jinf t) ^ 2 := by
        filter_upwards [h_ae_full] with t ⟨hint_u, hJ_eq⟩
        refine pow_le_pow_left₀ (setIntegral_nonneg (hA_meas j) fun _ _ ↦
          Real.rpow_nonneg (abs_nonneg _) _) ?_ 2
        rw [hJ_eq]; exact setIntegral_le_integral hint_u
          (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      have hj_int : IntegrableOn hj (Set.Ioi (0 : ℝ)) volume := hJinf_sq_int.mono'
        ((aestronglyMeasurable_setIntegral_space (hA_meas j) Subset.rfl
          (hu_meas.norm.aemeasurable.pow_const (a / 2)).aestronglyMeasurable).pow 2)
        (hj_le.mono fun _ ht ↦ by dsimp only [hj]; rwa [Real.norm_of_nonneg (sq_nonneg _)])
      refine ⟨hj, hj_int, (integral_mono_ae hc_j_int (hj_int.mono_set hIoo_sub) ?_).trans
        (setIntegral_mono_set hj_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          hIoo_sub.eventuallySubset), Filter.Eventually.of_forall fun _ ↦ rfl⟩
      filter_upwards [ae_mono (Measure.restrict_mono hIoo_sub le_rfl) h_ae_full] with t ⟨hint_u, _⟩
      refine pow_le_pow_left₀ (setIntegral_nonneg hB_meas fun x _ ↦ mul_nonneg (Real.rpow_nonneg
        (abs_nonneg _) _) (scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ (R j) γ (hR j) (x, t))) ?_ 2
      have h_ae_ball : closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R j) =ᵐ[volume]
          ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R j) :=
        Measure.addHaar_closedBall_ae_eq_ball volume 0 (2 * R j)
      have h_ae_ann :
          closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R j) \ ball 0 (R j) =ᵐ[volume] A j :=
        h_ae_ball.diff (by rfl : ball (0 : EuclideanSpace ℝ (Fin N)) (R j) =ᵐ[volume] ball 0 (R j))
      have hφ_cont : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ (φ j) (x, t)) :=
        (φ j).continuous.comp (continuous_id.prodMk continuous_const)
      calc ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R j) \ ball 0 (R j),
              |u (x, t)| ^ (a / 2) * (φ j) (x, t)
          ≤ ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R j) \ ball 0 (R j),
              |u (x, t)| ^ (a / 2) := by
            refine setIntegral_mono ?_ hint_u.integrableOn fun x ↦ ?_
            · exact (hint_u.integrableOn.bdd_mul hφ_cont.aestronglyMeasurable.restrict
                (Filter.Eventually.of_forall fun x ↦ by
                  rw [Real.norm_of_nonneg
                    (scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ (R j) γ (hR j) (x, t))]
                  exact scaledSpaceTimeTest_le_one ϱ hϱ κ hκ (R j) γ (hR j) (x, t))).congr
                (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
            · exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg _) _)
                (scaledSpaceTimeTest_le_one ϱ hϱ κ hκ (R j) γ (hR j) (x, t))
        _ = ∫ x in A j, |u (x, t)| ^ (a / 2) := setIntegral_congr_set h_ae_ann
    choose g hg_int hcg hg_eq using hterm_le
    have hsum_int := integrable_finsetSum (Finset.range n) fun j _ ↦ hg_int j
    have hsum_le_J : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ∑ j ∈ Finset.range n, g j t ≤ (Jinf t) ^ 2 := by
      filter_upwards [h_ae_full, (ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr
        fun j _ ↦ hg_eq j] with t ⟨hint_u, hJ_eq⟩ hgt
      rw [Finset.sum_congr rfl fun j hj ↦ hgt j hj]
      have hterm_nn : ∀ j ∈ Finset.range n, 0 ≤ ∫ x in A j, |u (x, t)| ^ (a / 2) := fun j _ ↦
        setIntegral_nonneg (hA_meas j) fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have hunion_eq : ∑ j ∈ Finset.range n, ∫ x in A j, |u (x, t)| ^ (a / 2) =
          ∫ x in ⋃ j ∈ Finset.range n, A j, |u (x, t)| ^ (a / 2) :=
        (integral_biUnion_finset (Finset.range n) (fun j _ ↦ hA_meas j)
          (fun _ _ _ _ hij ↦ hA_disj hij) fun j _ ↦ hint_u.integrableOn).symm
      have hunion_le : ∫ x in ⋃ j ∈ Finset.range n, A j, |u (x, t)| ^ (a / 2) ≤ Jinf t := by
        rw [hJ_eq]; exact setIntegral_le_integral hint_u
          (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      exact (Finset.sum_sq_le_sq_sum_of_nonneg hterm_nn).trans (by
        rw [hunion_eq]
        exact pow_le_pow_left₀ (by rw [← hunion_eq]; exact Finset.sum_nonneg hterm_nn) hunion_le 2)
    exact (Finset.sum_le_sum fun j _ ↦ hcg j).trans (by
      rw [← integral_finsetSum (Finset.range n) fun j _ ↦ hg_int j]
      exact (integral_mono_ae hsum_int hJinf_sq_int hsum_le_J).trans hJinf_sq_le_M)
  exact (summable_of_sum_range_le
    (fun j ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _) hsum_le).tendsto_atTop_zero

/-- Global $L^2$-boundedness tail-vanishing: if `2 * R_j ≤ R_{j+1}` and `∫_0^{2 R_j^γ} J_{R_j}(t)^2
dt ≤ M` uniformly in `j`, then both the temporal tail integral on `(R_j^γ, 2 R_j^γ)` and the
spatial annulus integral on `closedBall 0 (2 R_j) \ ball 0 R_j` tend to `0` as `j → ∞`. -/
theorem tendsto_localizedMass_tail_zero_of_bdd {N κ : ℕ} (hκ : 1 ≤ κ) {a γ : ℝ} (hγ : 0 < γ)
    {ϱ : ℝ → ℝ} (hϱ : IsStandardRadialCutoff ϱ) {R : ℕ → ℝ} (hR : ∀ j, 0 < R j)
    (hR_step : ∀ j, 2 * R j ≤ R (j + 1)) {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_meas : AEStronglyMeasurable u ((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))))
    (hu_mass_int : ∀ j, IntegrableOn (fun t ↦ (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ
      (R j) γ (hR j)) a t) ^ 2) (Set.Ioo 0 (2 * R j ^ γ)) volume)
    (hu_slice_int : ∀ j, ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), Integrable (fun x ↦
      |u (x, t)| ^ (a / 2) * scaledSpaceTimeTest ϱ hϱ κ hκ (R j) γ (hR j) (x, t)) volume)
    (hM : ∃ M : ℝ, ∀ j, ∫ t in Set.Ioo 0 (2 * R j ^ γ), (localizedMass u
      (scaledSpaceTimeTest ϱ hϱ κ hκ (R j) γ (hR j)) a t) ^ 2 ≤ M) :
    Tendsto (fun j ↦ ∫ t in Set.Ioo (R j ^ γ) (2 * R j ^ γ), (localizedMass u
      (scaledSpaceTimeTest ϱ hϱ κ hκ (R j) γ (hR j)) a t) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun j ↦ ∫ t in Set.Ioo 0 (2 * R j ^ γ), (∫ x in closedBall
      (0 : EuclideanSpace ℝ (Fin N)) (2 * R j) \ ball 0 (R j), |u (x, t)| ^ (a / 2) *
      scaledSpaceTimeTest ϱ hϱ κ hκ (R j) γ (hR j) (x, t)) ^ 2) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hM
  have hM0 : 0 ≤ M := le_trans (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _) (hM 0)
  let φ := fun j ↦ scaledSpaceTimeTest (N := N) ϱ hϱ κ hκ (R j) γ (hR j)
  have hR_tend : Tendsto R atTop atTop := tendsto_atTop_of_step (hR 0) hR_step
  have hRγ_tend : Tendsto (fun j ↦ R j ^ γ) atTop atTop := (tendsto_rpow_atTop hγ).comp hR_tend
  let F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ≥0∞ := fun pt ↦ ENNReal.ofReal (|u pt| ^ (a / 2))
  let Iinf : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ x, F (x, t)
  obtain ⟨hIinf_meas, hF_slice, hIinf_sq_lint⟩ :=
    lintegral_Iinf_sq_le hκ hγ hϱ hR hR_tend hu_meas hu_mass_int hu_slice_int hM
  let Jinf : ℝ → ℝ := fun t ↦ (Iinf t).toReal
  have hJinf_fin : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), Iinf t ≠ ⊤ := by
    filter_upwards [ae_lt_top' (hIinf_meas.pow_const 2)
      (lt_of_le_of_lt hIinf_sq_lint ENNReal.ofReal_lt_top).ne] with t ht htop
    change (Iinf t) ^ 2 < ⊤ at ht
    rw [htop, ENNReal.top_pow (by omega : (2 : ℕ) ≠ 0)] at ht; exact lt_irrefl ⊤ ht
  have hJinf_lint : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((Jinf t) ^ 2) ≤ ENNReal.ofReal M := by
    refine (lintegral_mono_ae ?_).trans hIinf_sq_lint
    filter_upwards [hJinf_fin] with t ht
    dsimp [Jinf]; rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg 2, ENNReal.ofReal_toReal ht]
  have hJinf_sq_int : IntegrableOn (fun t ↦ (Jinf t) ^ 2) (Set.Ioi (0 : ℝ)) volume :=
    ⟨hIinf_meas.ennreal_toReal.aestronglyMeasurable.pow 2, by
      simp only [HasFiniteIntegral, fun t ↦ show ‖(Jinf t) ^ 2‖ₑ = ENNReal.ofReal ((Jinf t) ^ 2) by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]]
      exact lt_of_le_of_lt hJinf_lint ENNReal.ofReal_lt_top⟩
  have hJinf_sq_le_M : ∫ t in Set.Ioi (0 : ℝ), (Jinf t) ^ 2 ≤ M := (ENNReal.ofReal_le_ofReal_iff
    hM0).mp (by rwa [ofReal_integral_eq_lintegral_ofReal hJinf_sq_int
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)])
  have h_ae_full : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Integrable (fun x ↦ |u (x, t)| ^ (a / 2)) volume ∧ Jinf t = ∫ x, |u (x, t)| ^ (a / 2) ∧
      ∀ j, (localizedMass u (φ j) a t) ^ 2 ≤ (Jinf t) ^ 2 := by
    filter_upwards [hF_slice, hJinf_fin, ae_all_iff.mpr hu_slice_int] with t htF hfin ht_int
    have hint_u : Integrable (fun x ↦ |u (x, t)| ^ (a / 2)) volume :=
      ⟨htF.ennreal_toReal.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun _ ↦ by
        simp [ENNReal.toReal_ofReal (Real.rpow_nonneg (abs_nonneg _) _)]), by
        simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using hfin.lt_top⟩
    have hJ_eq : Jinf t = ∫ x, |u (x, t)| ^ (a / 2) := by
      have heq := ofReal_integral_eq_lintegral_ofReal hint_u
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      change ENNReal.ofReal _ = ∫⁻ x, ENNReal.ofReal (|u (x, t)| ^ (a / 2)) at heq
      change _ = Iinf t at heq; rw [← ENNReal.ofReal_toReal hfin] at heq
      have h2 := congrArg ENNReal.toReal heq
      rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg, ENNReal.toReal_ofReal
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)] at h2; exact h2.symm
    refine ⟨hint_u, hJ_eq, fun j ↦ pow_le_pow_left₀ (localizedMass_nonneg u
      (scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ (R j) γ (hR j)) a t) ?_ 2⟩
    rw [localizedMass_def, hJ_eq]; exact integral_mono (ht_int j) hint_u fun x ↦
      mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg _) _)
        (scaledSpaceTimeTest_le_one ϱ hϱ κ hκ (R j) γ (hR j) (x, t))
  refine ⟨?_, tendsto_spatial_annulus_zero hκ hϱ hR hR_step hu_meas hu_mass_int hu_slice_int
    hJinf_sq_int hJinf_sq_le_M (h_ae_full.mono fun _ ht ↦ ⟨ht.1, ht.2.1⟩)⟩
  have h_dom : Tendsto (fun j ↦ ∫ t in Set.Ioi (0 : ℝ),
      (Set.Ioi (R j ^ γ)).indicator (fun s ↦ (Jinf s) ^ 2) t) atTop (𝓝 0) := by
    nth_rw 2 [← (by simp : ∫ _ in Set.Ioi (0 : ℝ), (0 : ℝ) = 0)]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun s ↦ (Jinf s) ^ 2)
      (fun _ ↦ hJinf_sq_int.aestronglyMeasurable.indicator measurableSet_Ioi) hJinf_sq_int
      (fun j ↦ Filter.Eventually.of_forall fun t ↦ by
        by_cases ht : t ∈ Set.Ioi (R j ^ γ) <;> simp [ht, sq_nonneg])
      (Filter.Eventually.of_forall fun t ↦ tendsto_const_nhds.congr'
        (((hRγ_tend.eventually_ge_atTop t).mono fun _ hj ↦ not_lt.mpr hj).mono fun _ hj ↦ by
          simp [hj]))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_dom (fun j ↦
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _) (fun j ↦ ?_)
  have hsub_0 : Set.Ioo (R j ^ γ) (2 * R j ^ γ) ⊆ Set.Ioi (0 : ℝ) := fun _ ht ↦
    lt_trans (Real.rpow_pos_of_pos (hR j) γ) ht.1
  calc ∫ t in Set.Ioo (R j ^ γ) (2 * R j ^ γ), (localizedMass u (φ j) a t) ^ 2
      ≤ ∫ t in Set.Ioo (R j ^ γ) (2 * R j ^ γ), (Jinf t) ^ 2 := by
        refine integral_mono_ae ((hu_mass_int j).mono_set fun _ ht ↦ ⟨hsub_0 ht, ht.2⟩)
          (hJinf_sq_int.mono_set hsub_0) ?_
        filter_upwards [ae_mono (Measure.restrict_mono hsub_0 le_rfl) h_ae_full] with t ht
        exact ht.2.2 j
    _ ≤ ∫ t in Set.Ioi (R j ^ γ), (Jinf t) ^ 2 := setIntegral_mono_set
        (hJinf_sq_int.mono_set fun _ ht ↦ lt_trans (Real.rpow_pos_of_pos (hR j) γ) ht)
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (show Set.Ioo (R j ^ γ) (2 * R j ^ γ) ⊆ Set.Ioi (R j ^ γ) from fun _ ht ↦
          ht.1).eventuallySubset
    _ = ∫ t in Set.Ioi (0 : ℝ), (Set.Ioi (R j ^ γ)).indicator (fun s ↦ (Jinf s) ^ 2) t := by
        rw [setIntegral_indicator measurableSet_Ioi,
          inter_eq_right.mpr fun _ ht ↦ lt_trans (Real.rpow_pos_of_pos (hR j) γ) ht]

/-- Extraction of `u = 0` almost everywhere on `ℝ^N × (0, ∞)` from vanishing localized $L^2$ mass
along a sequence `R_j → ∞`. -/
theorem ae_eq_zero_of_tendsto_localizedMass_zero {N κ : ℕ} (hκ : 1 ≤ κ) {a γ : ℝ} (ha : 0 < a)
    (hγ : 0 < γ) {ϱ : ℝ → ℝ} (hϱ : IsStandardRadialCutoff ϱ) {R : ℕ → ℝ} (hR : ∀ j, 0 < R j)
    (hR_tend : Tendsto R atTop atTop) {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_loc : LocallyIntegrableOn u (Set.univ ×ˢ Set.Ici (0 : ℝ)) (volume.prod volume))
    (hu_mass_int : ∀ j, IntegrableOn (fun t ↦ (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ
      (R j) γ (hR j)) a t) ^ 2) (Set.Ioo 0 (2 * R j ^ γ)) volume)
    (hu_slice_int : ∀ j, ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), Integrable (fun x ↦
      |u (x, t)| ^ (a / 2) * scaledSpaceTimeTest ϱ hϱ κ hκ (R j) γ (hR j) (x, t)) volume)
    (h_tend : Tendsto (fun j ↦ ∫ t in Set.Ioo 0 (2 * R j ^ γ), (localizedMass u
      (scaledSpaceTimeTest ϱ hϱ κ hκ (R j) γ (hR j)) a t) ^ 2) atTop (𝓝 0)) :
    u =ᵐ[volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))] 0 := by
  have hRγ_tend : Tendsto (fun j ↦ R j ^ γ) atTop atTop := (tendsto_rpow_atTop hγ).comp hR_tend
  have hu_aesm : AEStronglyMeasurable u
      ((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))) :=
    (hu_loc.mono_set (prod_mono Subset.rfl Ioi_subset_Ici_self)).aestronglyMeasurable
  let u' : EuclideanSpace ℝ (Fin N) × ℝ → ℝ := hu_aesm.mk u
  have hu'_eq : u =ᵐ[(volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))] u' :=
    hu_aesm.ae_eq_mk
  have hu'_meas : Measurable u' := hu_aesm.stronglyMeasurable_mk.measurable
  have h_ball : ∀ n : ℕ,
      u' =ᵐ[(volume.prod volume).restrict (ball 0 n ×ˢ Set.Ioo (0 : ℝ) n)] 0 := fun n ↦ by
    obtain ⟨j₀, hj₀_x, hj₀_t⟩ :=
      ((hR_tend.eventually_ge_atTop n).and (hRγ_tend.eventually_ge_atTop n)).exists
    have hIoo_sub : Set.Ioo (0 : ℝ) n ⊆ Set.Ioo 0 (2 * R j₀ ^ γ) := fun t ht ↦
      ⟨ht.1, lt_of_lt_of_le ht.2 (by linarith [Real.rpow_pos_of_pos (hR j₀) γ])⟩
    have h_eq_on : ∀ j (hjx : (n : ℝ) ≤ R j) (hjt : (n : ℝ) ≤ R j ^ γ) {t : ℝ},
        t ∈ Set.Ioo (0 : ℝ) n → Set.EqOn (fun x ↦ |u (x, t)| ^ (a / 2)) (fun x ↦ |u (x, t)| ^
          (a / 2) * scaledSpaceTimeTest ϱ hϱ κ hκ (R j) γ (hR j) (x, t)) (ball 0 n) :=
      fun j hjx hjt t ht x hx ↦ by
        dsimp only; rw [scaledSpaceTimeTest_eq_one_of_mem ϱ hϱ κ hκ (R j) γ (hR j)
          (lt_of_lt_of_le (mem_ball_zero_iff.mp hx) hjx)
          (by rw [abs_of_pos ht.1]; exact lt_of_lt_of_le ht.2 hjt), mul_one]
    have hslice_n : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) n)),
        IntegrableOn (fun x ↦ |u (x, t)| ^ (a / 2)) (ball 0 n) volume := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_mono (Measure.restrict_mono
        (hIoo_sub.trans Ioo_subset_Ioi_self) le_rfl) (hu_slice_int j₀)] with t ht ht_int
      exact (ht_int.integrableOn.mono_set (subset_univ _)).congr_fun
        (fun x hx ↦ (h_eq_on j₀ hj₀_x hj₀_t ht hx).symm) measurableSet_ball
    have h_f_aesm : AEStronglyMeasurable (fun t ↦ (∫ x in ball 0 n, |u (x, t)| ^ (a / 2)) ^ 2)
        (volume.restrict (Set.Ioo (0 : ℝ) n)) := (aestronglyMeasurable_setIntegral_space
      measurableSet_ball (hIoo_sub.trans Ioo_subset_Ioi_self)
      (hu_aesm.norm.aemeasurable.pow_const (a / 2)).aestronglyMeasurable).pow 2
    have h_bound : ∀ j (hjx : (n : ℝ) ≤ R j) (hjt : (n : ℝ) ≤ R j ^ γ)
        (hsub : Set.Ioo (0 : ℝ) n ⊆ Set.Ioo 0 (2 * R j ^ γ)), ∀ᵐ t ∂(volume.restrict
          (Set.Ioo (0 : ℝ) n)), (∫ x in ball 0 n, |u (x, t)| ^ (a / 2)) ^ 2 ≤
          (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ (R j) γ (hR j)) a t) ^ 2 := by
      intro j hjx hjt hsub
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_mono (Measure.restrict_mono
        (hsub.trans Ioo_subset_Ioi_self) le_rfl) (hu_slice_int j)] with t ht ht_int
      refine pow_le_pow_left₀ (setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg
        (abs_nonneg _) _) ?_ 2
      rw [localizedMass_def, setIntegral_congr_fun measurableSet_ball (h_eq_on j hjx hjt ht)]
      exact setIntegral_le_integral ht_int (Filter.Eventually.of_forall fun x ↦ mul_nonneg
        (Real.rpow_nonneg (abs_nonneg _) _) (scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ (R j) γ (hR j)
        (x, t)))
    have h_int_n : IntegrableOn (fun t ↦ (∫ x in ball 0 n, |u (x, t)| ^ (a / 2)) ^ 2)
        (Set.Ioo (0 : ℝ) n) volume := by
      refine ((hu_mass_int j₀).mono_set hIoo_sub).mono' h_f_aesm ?_
      filter_upwards [h_bound j₀ hj₀_x hj₀_t hIoo_sub] with t h
      rwa [Real.norm_of_nonneg (sq_nonneg _)]
    have h_ev_le : ∀ᶠ j in atTop, ∫ t in Set.Ioo (0 : ℝ) n, (∫ x in ball 0 n, |u (x, t)| ^
        (a / 2)) ^ 2 ≤ ∫ t in Set.Ioo 0 (2 * R j ^ γ), (localizedMass u (scaledSpaceTimeTest ϱ hϱ
          κ hκ (R j) γ (hR j)) a t) ^ 2 := by
      filter_upwards [(hR_tend.eventually_ge_atTop n).and (hRγ_tend.eventually_ge_atTop n)]
        with j ⟨hjx, hjt⟩
      have hIoo_j : Set.Ioo (0 : ℝ) n ⊆ Set.Ioo 0 (2 * R j ^ γ) := fun t ht ↦
        ⟨ht.1, lt_of_lt_of_le ht.2 (by linarith [Real.rpow_pos_of_pos (hR j) γ])⟩
      exact (integral_mono_ae h_int_n ((hu_mass_int j).mono_set hIoo_j) (h_bound j hjx hjt
        hIoo_j)).trans (setIntegral_mono_set (hu_mass_int j) (Filter.Eventually.of_forall fun _ ↦
          sq_nonneg _) hIoo_j.eventuallySubset)
    have h_t_zero := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦
      sq_nonneg _) h_int_n).mp (le_antisymm (ge_of_tendsto h_tend h_ev_le)
        (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _))
    have h_ae_slice_u' : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) n)),
        ∀ᵐ x ∂(volume.restrict (ball 0 n)), u' (x, t) = 0 := by
      have h1 :
          u =ᵐ[(volume.restrict (ball 0 n)).prod (volume.restrict (Set.Ioo (0 : ℝ) n))] u' := by
        rw [Measure.prod_restrict]; exact ae_mono (Measure.restrict_mono (prod_mono (subset_univ _)
          (hIoo_sub.trans Ioo_subset_Ioi_self)) le_rfl) hu'_eq
      filter_upwards [h_t_zero, hslice_n, ae_swap_prod h1] with t ht0 hxt hu_eq
      have hx_zero := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦
        Real.rpow_nonneg (abs_nonneg _) _) hxt).mp (sq_eq_zero_iff.mp ht0)
      filter_upwards [hx_zero, hu_eq] with x hxr hueq
      have hpow0 : |u (x, t)| ^ (a / 2) = 0 := hxr
      rw [Real.rpow_eq_zero (abs_nonneg _) (by positivity : a / 2 ≠ 0), abs_eq_zero] at hpow0
      rw [← hueq, hpow0]
    rw [← Measure.prod_restrict]; have hmeas_set : MeasurableSet
        {pt : EuclideanSpace ℝ (Fin N) × ℝ | u' pt = 0} :=
      measurableSet_eq_fun hu'_meas measurable_const
    rw [show u' =ᵐ[(volume.restrict (ball 0 n)).prod (volume.restrict (Set.Ioo (0 : ℝ) n))] 0 ↔
      ∀ᵐ pt ∂((volume.restrict (ball 0 n)).prod (volume.restrict (Set.Ioo (0 : ℝ) n))), u' pt = 0
      from Iff.rfl, Measure.ae_prod_iff_ae_ae hmeas_set]
    rwa [← Measure.ae_ae_comm hmeas_set] at h_ae_slice_u'
  have huniv_eq : (Set.univ ×ˢ Set.Ioi (0 : ℝ) : Set (EuclideanSpace ℝ (Fin N) × ℝ)) =
      ⋃ n : ℕ, ball 0 n ×ˢ Set.Ioo (0 : ℝ) n := by
    ext ⟨x, t⟩; simp only [mem_prod, mem_univ, mem_Ioi, true_and, mem_iUnion, mem_ball_zero_iff,
      mem_Ioo]
    exact ⟨fun ht ↦ let ⟨n, hn⟩ := exists_nat_gt (max ‖x‖ t)
      ⟨n, lt_of_le_of_lt (le_max_left _ _) hn, ht, lt_of_le_of_lt (le_max_right _ _) hn⟩,
      fun ⟨_, _, ht, _⟩ ↦ ht⟩
  have hu'_univ : u' =ᵐ[(volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))] 0 := by
    have hmeas_ne : MeasurableSet {pt : EuclideanSpace ℝ (Fin N) × ℝ | ¬ u' pt = 0} :=
      (measurableSet_eq_fun hu'_meas measurable_const).compl
    rw [show u' =ᵐ[(volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))] 0 ↔ ∀ᵐ pt
      ∂((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))), u' pt = 0 from Iff.rfl,
      ae_iff, Measure.restrict_apply hmeas_ne, huniv_eq, Set.inter_iUnion]
    exact measure_iUnion_null fun n ↦ by
      rw [← Measure.restrict_apply hmeas_ne, ← ae_iff]; exact h_ball n
  rw [Measure.volume_eq_prod]; exact hu'_eq.trans hu'_univ

end TailVanishing

end Papers.arxiv_2203_10911

end
