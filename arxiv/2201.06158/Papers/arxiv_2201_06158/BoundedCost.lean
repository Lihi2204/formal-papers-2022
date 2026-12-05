module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piernicola Bettiol, Carlo Mariconda,
   "Uniform boundedness for the optimal controls of a discontinuous, non-convex Bolza problem",
   arXiv:2201.06158, https://arxiv.org/abs/2201.06158. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_06158.GrowthConditions

import PaperLib.Analysis.ODE.LebesgueGronwall
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.Lattice
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Uniform Integral Cost Bounds for Discontinuous Bolza Problems

Direct proof of the uniform integral cost bounds (cf. Mariconda, *Trans. Amer. Math. Soc.*,
Lemma 5.3) used in Corollary 4.5 of P. Bettiol and C. Mariconda, *Uniform boundedness for the
optimal controls of a discontinuous, non--convex Bolza problem* (`arXiv:2201.06158v1`).

## Main declarations

* `Papers.arxiv_2201_06158.integral_cost_uniform_bound_case1`: uniform upper bound on
  $\int_t^T \Lambda(s, y_*(s), u_*(s))\,ds$ for global minimizers in the calculus of variations
  setting ($b \equiv \mathrm{id}$, $\mathcal{S}$ convex, $\mathcal{U} = \mathbb{R}^n$) with
  endpoint cost $g$ bounded from below on $\mathcal{S}$.
* `Papers.arxiv_2201_06158.integral_cost_uniform_bound_case2`: uniform upper bound on
  $\int_t^T \Lambda(s, y_*(s), u_*(s))\,ds$ for global minimizers when $g$ is real-valued,
  locally bounded, and bounded from below, and either $0 \in \mathcal{U}$ or
  $\mathcal{S} = \mathbb{R}^n$ (proved via arclength time-reparametrization of an admissible pair).

## Source correspondence

* Section 4, proof of Corollary 4.5, Cases (1) and (2):
  `integral_cost_uniform_bound_case1`, `integral_cost_uniform_bound_case2`.

## Formalization notes

* Section 4, Corollary 4.5, Case (1): `integral_cost_uniform_bound_case1`
  adds the sharp lower-boundedness hypothesis on $g$ over $\mathcal{S}$ omitted in the prose of
  Case (1) (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology OptimalControl
open scoped ENNReal NNReal

namespace Papers.arxiv_2201_06158

section Helpers

variable {n m : ℕ}

private lemma ereal_add_le_of_le_sub_left {a b c : EReal} (hle : a + b ≤ c) {m : ℝ}
    (hm : (m : EReal) ≤ b) :
    a ≤ c + ((-m : ℝ) : EReal) := by
  have h1 : a + (m : EReal) ≤ c := (add_le_add_right hm a).trans hle
  have h2 := add_le_add_right h1 ((-m : ℝ) : EReal)
  rw [← add_assoc, add_comm ((-m : ℝ) : EReal) a, add_assoc, ← EReal.coe_add, neg_add_cancel,
    EReal.coe_zero, add_zero, add_comm ((-m : ℝ) : EReal) c] at h2
  exact h2

private lemma integral_cost_le_of_isBolzaMin_competitor
    {t T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))} {S : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {x : EuclideanSpace ℝ (Fin n)}
    {y_star : ℝ → EuclideanSpace ℝ (Fin n)} {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    {y₀ : ℝ → EuclideanSpace ℝ (Fin n)} {u₀ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hmin : IsBolzaMin t T Λ b U S g x y_star u_star)
    (hadm₀ : IsBolzaAdmissible t T Λ b U S g x y₀ u₀)
    {C m_g : ℝ} (hcost₀ : bolzaCost t T Λ g y₀ u₀ ≤ (C : EReal))
    (hmg : (m_g : EReal) ≤ g (y_star T)) :
    erealSetIntegral (fun s ↦ Λ s (y_star s) (u_star s)) t T ≤ ((max 0 (C - m_g) : ℝ) : EReal) := by
  have hle : bolzaCost t T Λ g y_star u_star ≤ (C : EReal) :=
    (((isBolzaMin_iff ..).mp hmin).2 y₀ u₀ hadm₀).trans hcost₀
  rw [bolzaCost_def] at hle
  have hsub := ereal_add_le_of_le_sub_left hle hmg
  rw [← EReal.coe_add, ← sub_eq_add_neg] at hsub
  exact hsub.trans (EReal.coe_le_coe_iff.mpr (le_max_right 0 (C - m_g)))

private lemma erealSetIntegral_and_bolzaCost_bounded
    {t₀ T t : ℝ} (ht₀t : t₀ ≤ t) (htT : t ≤ T)
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {g : EuclideanSpace ℝ (Fin n) → EReal}
    (hnb : ∀ s y u, Λ s y u ≠ ⊥) (hmeas : LebesgueBorelMeasurable Λ)
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy_cont : ContinuousOn y (Icc t T)) (hu_meas : AEMeasurable u (volume.restrict (Icc t T)))
    {M : ℝ} (hM : ∀ s ∈ Icc t T, |(Λ s (y s) (u s)).toReal| ≤ M)
    (hfin : ∀ s ∈ Icc t T, Λ s (y s) (u s) < ⊤)
    (hg_bot : g (y T) ≠ ⊥) (hg_top : g (y T) < ⊤) :
    erealSetIntegral (fun s ↦ Λ s (y s) (u s)) t T ≤ ((max 0 M * (T - t₀) : ℝ) : EReal) ∧
      bolzaCost t T Λ g y u ≤ ((max 0 M * (T - t₀) + (g (y T)).toReal : ℝ) : EReal) := by
  have hcomp : AEMeasurable (fun s ↦ Λ s (y s) (u s)) (volume.restrict (Icc t T)) :=
    aeMeasurable_comp_pair hmeas hy_cont hu_meas
  have hreal_meas : AEStronglyMeasurable (fun s ↦ (Λ s (y s) (u s)).toReal)
      (volume.restrict (Icc t T)) := hcomp.ereal_toReal.aestronglyMeasurable
  have hint_real : IntegrableOn (fun s ↦ (Λ s (y s) (u s)).toReal) (Icc t T) volume := by
    refine (integrableOn_const (C := max 0 M) (hs := measure_Icc_lt_top.ne)).mono' hreal_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs]
    exact (hM s hs).trans (le_max_right 0 M)
  have hpos_int : erealSetIntegral (fun s ↦ Λ s (y s) (u s)) t T =
      ((∫ s in Icc t T, (Λ s (y s) (u s)).toReal ∂volume : ℝ) : EReal) := by
    have hcongr : erealSetIntegral (fun s ↦ Λ s (y s) (u s)) t T =
        erealSetIntegral (fun s ↦ ((Λ s (y s) (u s)).toReal : EReal)) t T := by
      simp only [erealSetIntegral_def]
      have h1 : ∫⁻ s in Icc t T, (Λ s (y s) (u s)).toENNReal ∂volume =
          ∫⁻ s in Icc t T, ((Λ s (y s) (u s)).toReal : EReal).toENNReal ∂volume := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [EReal.coe_toReal (hfin s hs).ne (hnb s (y s) (u s))]
      have h2 : ∫⁻ s in Icc t T, (-Λ s (y s) (u s)).toENNReal ∂volume =
          ∫⁻ s in Icc t T, (-((Λ s (y s) (u s)).toReal : EReal)).toENNReal ∂volume := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [EReal.coe_toReal (hfin s hs).ne (hnb s (y s) (u s))]
      rw [h1, h2]
    rw [hcongr, erealSetIntegral_coe_eq_integral hint_real]
  have hint_le : ∫ s in Icc t T, (Λ s (y s) (u s)).toReal ∂volume ≤ max 0 M * (T - t₀) := by
    have h1 : ∫ s in Icc t T, (Λ s (y s) (u s)).toReal ∂volume ≤
        ∫ _ in Icc t T, max 0 M ∂volume := by
      refine integral_mono_ae hint_real (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact (le_abs_self _).trans ((hM s hs).trans (le_max_right 0 M))
    rw [setIntegral_const, Real.volume_real_Icc_of_le htT, smul_eq_mul] at h1
    have hmul : (T - t) * max 0 M ≤ max 0 M * (T - t₀) := by
      rw [mul_comm (T - t)]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left ht₀t T) (le_max_left 0 M)
    exact h1.trans hmul
  have hint_er : erealSetIntegral (fun s ↦ Λ s (y s) (u s)) t T ≤
      ((max 0 M * (T - t₀) : ℝ) : EReal) := by
    rw [hpos_int, EReal.coe_le_coe_iff]; exact hint_le
  refine ⟨hint_er, ?_⟩
  rw [bolzaCost_def]
  exact (add_le_add hint_er (EReal.coe_toReal hg_top.ne hg_bot).symm.le).trans_eq
    (EReal.coe_add _ _).symm

end Helpers

section ArclengthReparametrization

variable {n m : ℕ}

private lemma integrableOn_norm_of_admissible {t₀ T t : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))} {S : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {α d : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (ht₀t : t₀ ≤ t) (htT : t < T) (hnb : ∀ s y w, Λ s y w ≠ ⊥)
    (hmeas : LebesgueBorelMeasurable Λ) (hlg : HasLinearGrowthBelow t₀ T Λ U α d)
    (hg_bot : ∀ z, g z ≠ ⊥) (hadm : IsBolzaAdmissible t T Λ b U S g x y u) :
    IntegrableOn (fun s ↦ ‖u s‖) (Icc t T) volume := by
  have hcost_lt : bolzaCost t T Λ g y u < ⊤ := (isBolzaAdmissible_iff ..).mp hadm |>.2.2.2.2.2.2
  have hint_lt : erealSetIntegral (fun s ↦ Λ s (y s) (u s)) t T < ⊤ := by
    rw [bolzaCost_def] at hcost_lt
    by_contra! htop
    rw [top_le_iff.mp htop, EReal.top_add_of_ne_bot (hg_bot (y T))] at hcost_lt
    exact (lt_irrefl ⊤) hcost_lt
  set B : ℝ := max 0 (erealSetIntegral (fun s ↦ Λ s (y s) (u s)) t T).toReal
  have hB : 0 ≤ B := le_max_left 0 _
  have hint_B : erealSetIntegral (fun s ↦ Λ s (y s) (u s)) t T ≤ (B : EReal) := by
    rcases (hasLinearGrowthBelow_iff t₀ T Λ U α d).mp hlg with ⟨hα, hd, hlg_ae0⟩
    have hu_U := (isBolzaAdmissible_iff ..).mp hadm |>.2.2.2.2.1
    have hsubI : Icc t T ⊆ Icc t₀ T := Icc_subset_Icc_left ht₀t
    have hneg_lt : ∫⁻ s in Icc t T, (-Λ s (y s) (u s)).toENNReal ∂volume < ⊤ := by
      have hle : ∫⁻ s in Icc t T, (-Λ s (y s) (u s)).toENNReal ∂volume ≤
          ∫⁻ _ in Icc t T, ENNReal.ofReal d ∂volume := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubI hlg_ae0, hu_U] with s hs hu
        have hbd : ((-d : ℝ) : EReal) ≤ Λ s (y s) (u s) :=
          (EReal.coe_le_coe_iff.mpr (by linarith [mul_nonneg hα.le (norm_nonneg (u s))])).trans
            (hs (y s) (u s) hu)
        have hneg : -Λ s (y s) (u s) ≤ (d : EReal) := by
          simpa [EReal.neg_le_neg_iff] using EReal.neg_le_neg_iff.mpr hbd
        simpa [EReal.real_coe_toENNReal] using EReal.toENNReal_le_toENNReal hneg
      refine lt_of_le_of_lt hle ?_
      rw [setLIntegral_const, Real.volume_Icc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hne_bot := erealSetIntegral_ne_bot hneg_lt
    rw [← EReal.coe_toReal hint_lt.ne hne_bot, EReal.coe_le_coe_iff]
    exact le_max_right 0 _
  exact (prop_role_phi_c ht₀t htT hnb hmeas hlg le_rfl le_rfl integrableOn_zero hadm
    hint_B).2.2.1

private lemma open_preconnected_sub_Ioo_eq_Ioo {t T : ℝ} {C : Set ℝ}
    (hC_open : IsOpen C) (hC_ne : C.Nonempty) (hC_pre : IsPreconnected C)
    (hC_sub : C ⊆ Ioo t T) :
    C = Ioo (sInf C) (sSup C) := by
  have hbdd_below : BddBelow C := ⟨t, fun _ hx ↦ (hC_sub hx).1.le⟩
  have hbdd_above : BddAbove C := ⟨T, fun _ hx ↦ (hC_sub hx).2.le⟩
  ext x
  constructor
  · intro hx
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hC_open x hx
    have h1 : x - δ / 2 ∈ C := hball (by
      simp only [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
        abs_of_pos (half_pos hδ)]; linarith)
    have h2 : x + δ / 2 ∈ C := hball (by
      simp only [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
        abs_of_pos (half_pos hδ)]; linarith)
    exact ⟨lt_of_le_of_lt (csInf_le hbdd_below h1) (by linarith),
      lt_of_lt_of_le (by linarith) (le_csSup hbdd_above h2)⟩
  · rintro ⟨hx1, hx2⟩
    obtain ⟨a, haC, hax⟩ := (csInf_lt_iff hbdd_below hC_ne).mp hx1
    obtain ⟨b, hbC, hxb⟩ := (lt_csSup_iff hbdd_above hC_ne).mp hx2
    exact hC_pre.ordConnected.out haC hbC ⟨hax.le, hxb.le⟩

private lemma preimage_null_of_arclength_inverse
    {t T : ℝ} {φ L r : ℝ → ℝ}
    (hφ_ge : ∀ τ, 1 ≤ φ τ)
    (hφ_int : IntegrableOn φ (Icc t T) volume)
    (hL_eq : ∀ a b, a ∈ Icc t T → b ∈ Icc t T → L b - L a = ∫ τ in a..b, φ τ)
    (hr_mem : ∀ s ∈ Icc t T, r s ∈ Icc t T)
    (hr_inv : ∀ s ∈ Icc t T, L (r s) = s - t)
    {N : Set ℝ} (hN : volume N = 0) :
    volume {s ∈ Ioo t T | r s ∈ N} = 0 := by
  classical
  have hN_Ioo : volume (N ∩ Ioo t T) = 0 :=
    le_antisymm ((measure_mono inter_subset_left).trans hN.le) bot_le
  have hr_inj : InjOn r (Icc t T) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have h1 := hr_inv s₁ hs₁
    have h2 := hr_inv s₂ hs₂
    rw [heq] at h1
    linarith
  have h_ends : volume {s ∈ Ioo t T | r s = t ∨ r s = T} = 0 := by
    refine Set.Finite.measure_zero ?_ volume
    refine Set.Finite.of_finite_image (f := r) ?_ (hr_inj.mono fun _ h ↦ Ioo_subset_Icc_self h.1)
    refine ((Set.finite_singleton t).union (Set.finite_singleton T)).subset ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hs.2
  have h_split_sub : {s ∈ Ioo t T | r s ∈ N} ⊆
      {s ∈ Ioo t T | r s ∈ N ∩ Ioo t T} ∪ {s ∈ Ioo t T | r s = t ∨ r s = T} := by
    rintro s ⟨hs, hsN⟩
    have hrs := hr_mem s (Ioo_subset_Icc_self hs)
    rcases hrs.1.eq_or_lt with hrt | hrt
    · exact Or.inr ⟨hs, Or.inl hrt.symm⟩
    · rcases hrs.2.eq_or_lt with hrT | hrT
      · exact Or.inr ⟨hs, Or.inr hrT⟩
      · exact Or.inl ⟨hs, hsN, hrt, hrT⟩
  refine le_antisymm ((measure_mono h_split_sub).trans ?_) bot_le
  refine (measure_union_le _ _).trans ?_
  rw [h_ends, add_zero]
  refine le_of_forall_pos_le_add fun ε_enn hε_enn ↦ ?_
  rw [zero_add]
  rcases eq_or_ne ε_enn ⊤ with rfl | hε_ne_top
  · exact le_top
  set ε_nn : ℝ≥0 := ε_enn.toNNReal
  have hε_coe : (ε_nn : ℝ≥0∞) = ε_enn := ENNReal.coe_toNNReal hε_ne_top
  set ε : ℝ := (ε_nn : ℝ)
  have hε : 0 < ε := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp (hε_coe.symm ▸ hε_enn))
  have h_open_seq : ∀ k : ℕ, ∃ U : Set ℝ,
      N ∩ Ioo t T ⊆ U ∧ IsOpen U ∧ U ⊆ Ioo t T ∧
        volume U < ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
    intro k
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨U₀, hNU₀, hU₀_open, hU₀_vol⟩ :=
      Set.exists_isOpen_lt_of_lt (N ∩ Ioo t T) (ENNReal.ofReal (1 / ((k : ℝ) + 1)))
        (hN_Ioo.symm ▸ hpos)
    refine ⟨U₀ ∩ Ioo t T, subset_inter hNU₀ inter_subset_right, hU₀_open.inter isOpen_Ioo,
      inter_subset_right, lt_of_le_of_lt (measure_mono inter_subset_left) hU₀_vol⟩
  choose U hNU hU_open hU_sub hU_vol using h_open_seq
  have hU_tend : Tendsto (fun k : ℕ ↦ volume.restrict (Icc t T) (U k)) atTop (𝓝 0) := by
    have h_ofR : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa [ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_ofR
      (fun _ ↦ bot_le) fun k ↦ ?_
    exact (Measure.restrict_apply_le _ _).trans (hU_vol k).le
  have h_int_tend : Tendsto (fun k : ℕ ↦ ∫ τ in U k, φ τ ∂(volume.restrict (Icc t T)))
      atTop (𝓝 0) := hφ_int.integrable.tendsto_setIntegral_nhds_zero hU_tend
  obtain ⟨k, hk⟩ := (h_int_tend.eventually (Iio_mem_nhds hε)).exists
  set O : Set ℝ := U k
  have hO_open : IsOpen O := hU_open k
  have hO_sub : O ⊆ Ioo t T := hU_sub k
  have hO_int : ∫ τ in O, φ τ ≤ ε := by
    have hk' : ∫ τ in O, φ τ ∂(volume.restrict (Icc t T)) < ε := hk
    rw [Measure.restrict_restrict (hO_open.measurableSet),
      inter_eq_self_of_subset_left (hO_sub.trans Ioo_subset_Icc_self)] at hk'
    exact hk'.le
  let q_to_comp : {q : ℚ // (q : ℝ) ∈ O} → Set ℝ := fun q ↦ connectedComponentIn O (q.1 : ℝ)
  let compSet : Set (Set ℝ) := Set.range q_to_comp
  have : Countable compSet := (Set.countable_range q_to_comp).to_subtype
  have h_cover : O = ⋃ C : compSet, (C : Set ℝ) := by
    ext x
    simp only [mem_iUnion, Subtype.exists]
    constructor
    · intro hx
      have hc_open : IsOpen (connectedComponentIn O x) := hO_open.connectedComponentIn
      have hc_ne : (connectedComponentIn O x).Nonempty := ⟨x, mem_connectedComponentIn hx⟩
      obtain ⟨q, hq⟩ :=
        DenseRange.exists_mem_open (Rat.denseRange_cast (𝕜 := ℝ)) hc_open hc_ne
      have hqO : (q : ℝ) ∈ O := connectedComponentIn_subset O x hq
      refine ⟨connectedComponentIn O (q : ℝ), ⟨⟨q, hqO⟩, rfl⟩, ?_⟩
      rw [← connectedComponentIn_eq hq]
      exact mem_connectedComponentIn hx
    · rintro ⟨C, ⟨q, rfl⟩, hxC⟩
      exact connectedComponentIn_subset O (q.1 : ℝ) hxC
  have h_disj : Pairwise (Function.onFun Disjoint fun C : compSet ↦ (C : Set ℝ)) := by
    intro C₁ C₂ hne
    rcases C₁.2 with ⟨q₁, hq₁⟩
    rcases C₂.2 with ⟨q₂, hq₂⟩
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    have hz₁' : z ∈ connectedComponentIn O (q₁.1 : ℝ) := by rw [← hq₁] at hz₁; exact hz₁
    have hz₂' : z ∈ connectedComponentIn O (q₂.1 : ℝ) := by rw [← hq₂] at hz₂; exact hz₂
    have heq : connectedComponentIn O (q₁.1 : ℝ) = connectedComponentIn O (q₂.1 : ℝ) :=
      (connectedComponentIn_eq hz₁').trans (connectedComponentIn_eq hz₂').symm
    exact hne (Subtype.ext (hq₁.symm.trans (heq.trans hq₂)))
  have h_meas : ∀ C : compSet, MeasurableSet (C : Set ℝ) := fun C ↦ by
    rcases C.2 with ⟨q, hq_eq⟩
    exact hq_eq ▸ hO_open.connectedComponentIn.measurableSet
  have hL_strict : StrictMonoOn L (Icc t T) := by
    intro a ha b hb hab
    have hsub := hL_eq a b ha hb
    have hint_pos : 0 < ∫ τ in a..b, φ τ := by
      rw [intervalIntegral.integral_of_le hab.le]
      have h1 : b - a ≤ ∫ τ in Ioc a b, φ τ := by
        have hcon : ∫ _ in Ioc a b, (1 : ℝ) ∂volume ≤ ∫ τ in Ioc a b, φ τ :=
          setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            (hφ_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha.1 hb.2)))
            measurableSet_Ioc fun τ _ ↦ hφ_ge τ
        simpa [Real.volume_real_Ioc_of_le hab.le] using hcon
      linarith
    linarith
  have h_comp_bound : ∀ C : compSet,
      volume {s ∈ Ioo t T | r s ∈ (C : Set ℝ)} ≤ ENNReal.ofReal (∫ τ in (C : Set ℝ), φ τ) := by
    intro C
    rcases C.2 with ⟨q, hq_eq⟩
    have hC_open : IsOpen (C : Set ℝ) := hq_eq ▸ hO_open.connectedComponentIn
    have hC_ne : (C : Set ℝ).Nonempty := hq_eq ▸ ⟨(q.1 : ℝ), mem_connectedComponentIn q.2⟩
    have hC_pre : IsPreconnected (C : Set ℝ) := hq_eq ▸ isPreconnected_connectedComponentIn
    have hC_sub : (C : Set ℝ) ⊆ Ioo t T :=
      hq_eq ▸ (connectedComponentIn_subset O (q.1 : ℝ)).trans hO_sub
    have hC_Ioo : (C : Set ℝ) = Ioo (sInf (C : Set ℝ)) (sSup (C : Set ℝ)) :=
      open_preconnected_sub_Ioo_eq_Ioo hC_open hC_ne hC_pre hC_sub
    have hbdd_b : BddBelow (C : Set ℝ) := ⟨t, fun _ hx ↦ (hC_sub hx).1.le⟩
    have hbdd_a : BddAbove (C : Set ℝ) := ⟨T, fun _ hx ↦ (hC_sub hx).2.le⟩
    have hInf_mem : sInf (C : Set ℝ) ∈ Icc t T :=
      ⟨le_csInf hC_ne fun _ hx ↦ (hC_sub hx).1.le,
        (csInf_le hbdd_b hC_ne.some_mem).trans (hC_sub hC_ne.some_mem).2.le⟩
    have hSup_mem : sSup (C : Set ℝ) ∈ Icc t T :=
      ⟨(hC_sub hC_ne.some_mem).1.le.trans (le_csSup hbdd_a hC_ne.some_mem),
        csSup_le hC_ne fun _ hx ↦ (hC_sub hx).2.le⟩
    have hInf_lt_Sup : sInf (C : Set ℝ) ≤ sSup (C : Set ℝ) :=
      csInf_le hbdd_b hC_ne.some_mem |>.trans (le_csSup hbdd_a hC_ne.some_mem)
    have hsub_Ioo : {s ∈ Ioo t T | r s ∈ (C : Set ℝ)} ⊆
        Ioo (t + L (sInf (C : Set ℝ))) (t + L (sSup (C : Set ℝ))) := by
      rintro s ⟨hs, hsC⟩
      rw [hC_Ioo] at hsC
      have hrs_mem := hr_mem s (Ioo_subset_Icc_self hs)
      have h1 := hL_strict hInf_mem hrs_mem hsC.1
      have h2 := hL_strict hrs_mem hSup_mem hsC.2
      rw [hr_inv s (Ioo_subset_Icc_self hs)] at h1 h2
      exact ⟨by linarith, by linarith⟩
    have hint_eq : ∫ τ in (C : Set ℝ), φ τ = L (sSup (C : Set ℝ)) - L (sInf (C : Set ℝ)) := by
      rw [hL_eq (sInf (C : Set ℝ)) (sSup (C : Set ℝ)) hInf_mem hSup_mem,
        intervalIntegral.integral_of_le hInf_lt_Sup, integral_Ioc_eq_integral_Ioo, ← hC_Ioo]
    calc volume {s ∈ Ioo t T | r s ∈ (C : Set ℝ)}
        ≤ volume (Ioo (t + L (sInf (C : Set ℝ))) (t + L (sSup (C : Set ℝ)))) :=
          measure_mono hsub_Ioo
      _ = ENNReal.ofReal (L (sSup (C : Set ℝ)) - L (sInf (C : Set ℝ))) := by
          rw [Real.volume_Ioo]; congr 1; ring
      _ = ENNReal.ofReal (∫ τ in (C : Set ℝ), φ τ) := by rw [hint_eq]
  have hsub_union : {s ∈ Ioo t T | r s ∈ N ∩ Ioo t T} ⊆
      ⋃ C : compSet, {s ∈ Ioo t T | r s ∈ (C : Set ℝ)} := by
    rintro s ⟨hs, hsN⟩
    have hrsO : r s ∈ O := hNU k hsN
    rw [h_cover, mem_iUnion] at hrsO
    rcases hrsO with ⟨C, hC⟩
    exact mem_iUnion.mpr ⟨C, hs, hC⟩
  have h_hasSum : HasSum (fun C : compSet ↦ ∫ τ in (C : Set ℝ), φ τ) (∫ τ in O, φ τ) := by
    rw [h_cover]
    exact hasSum_integral_iUnion h_meas h_disj
      (hφ_int.mono_set (h_cover ▸ hO_sub.trans Ioo_subset_Icc_self))
  have h_ennSum : (∑' C : compSet, ENNReal.ofReal (∫ τ in (C : Set ℝ), φ τ)) =
      ENNReal.ofReal (∫ τ in O, φ τ) := by
    have hnn : ∀ C : compSet, 0 ≤ ∫ τ in (C : Set ℝ), φ τ := fun C ↦
      setIntegral_nonneg (h_meas C) fun τ _ ↦ by linarith [hφ_ge τ]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn h_hasSum.summable, h_hasSum.tsum_eq]
  calc volume {s ∈ Ioo t T | r s ∈ N ∩ Ioo t T}
      ≤ volume (⋃ C : compSet, {s ∈ Ioo t T | r s ∈ (C : Set ℝ)}) := measure_mono hsub_union
    _ ≤ ∑' C : compSet, volume {s ∈ Ioo t T | r s ∈ (C : Set ℝ)} := measure_iUnion_le _
    _ ≤ ∑' C : compSet, ENNReal.ofReal (∫ τ in (C : Set ℝ), φ τ) :=
        tsum_le_tsum h_comp_bound
    _ = ENNReal.ofReal (∫ τ in O, φ τ) := h_ennSum
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hO_int
    _ = ε_enn := ENNReal.ofReal_coe_nnreal.trans hε_coe

private theorem exists_bounded_control_admissible_of_univ
    {t₀ T t θ α d : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {g : EuclideanSpace ℝ (Fin n) → EReal} {x : EuclideanSpace ℝ (Fin n)}
    (ht₀t : t₀ ≤ t) (htT : t < T)
    (hnb : ∀ s y w, Λ s y w ≠ ⊥) (hmeas : LebesgueBorelMeasurable Λ)
    (hθ : 0 ≤ θ) (hb_lg : ∀ y, ‖b y‖ ≤ θ * (1 + ‖y‖))
    (hU : IsControlCone U) (hg_bot : ∀ z, g z ≠ ⊥)
    (hlg : HasLinearGrowthBelow t₀ T Λ U α d)
    (hfin : ∀ s ∈ Icc t₀ T, ∀ y w, Λ s y w < ⊤)
    (hbnd : ∀ C ≥ 0, ∃ M ≥ 0, ∀ s ∈ Icc t₀ T,
      ∀ (y : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin m)),
        ‖y‖ + ‖w‖ ≤ C → |(Λ s y w).toReal| ≤ M)
    (hg_top : ∀ z, g z < ⊤)
    (h_ex : ∃ (y : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)),
      IsBolzaAdmissible t T Λ b U univ g x y u) :
    ∃ (y₀ : ℝ → EuclideanSpace ℝ (Fin n)) (u₀ : ℝ → EuclideanSpace ℝ (Fin m)),
      IsBolzaAdmissible t T Λ b U univ g x y₀ u₀ ∧
        (∀ s ∈ Icc t T, ‖u₀ s‖ ≤ 1) ∧
        (∀ s ∈ Icc t T, ‖y₀ s‖ ≤ (1 + ‖x‖) * Real.exp (θ * (T - t₀))) := by
  classical
  rcases h_ex with ⟨y, u, hadm⟩
  have hu_int : IntegrableOn (fun s ↦ ‖u s‖) (Icc t T) volume :=
    integrableOn_norm_of_admissible ht₀t htT hnb hmeas hlg hg_bot hadm
  have hadm' := (isBolzaAdmissible_iff t T Λ b U univ g x y u).mp hadm
  rcases hadm' with ⟨hy_w11, hu_meas, hy_deriv, hy_t, hu_U, _, _⟩
  let φ : ℝ → ℝ := fun τ ↦ 1 + ‖u τ‖
  have hφ_ge : ∀ τ, 1 ≤ φ τ := fun τ ↦ by dsimp [φ]; linarith [norm_nonneg (u τ)]
  have hφ_int : IntegrableOn φ (Icc t T) volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).add hu_int
  have hφ_ii : IntervalIntegrable φ volume t T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htT.le).mpr hφ_int
  let L : ℝ → ℝ := fun τ ↦ ∫ σ in t..τ, φ σ
  have hL_eq : ∀ a b, a ∈ Icc t T → b ∈ Icc t T → L b - L a = ∫ τ in a..b, φ τ :=
    fun a b ha hb ↦ by
      dsimp [L]
      rw [sub_eq_iff_eq_add', intervalIntegral.integral_add_adjacent_intervals
        (hφ_ii.mono_set (by
          rw [uIcc_of_le htT.le]
          exact uIcc_subset_Icc (left_mem_Icc.mpr htT.le) ha))
        (hφ_ii.mono_set (by rw [uIcc_of_le htT.le]; exact uIcc_subset_Icc ha hb))]
  have hL_diff : ∀ a b, a ∈ Icc t T → b ∈ Icc t T → a ≤ b → b - a ≤ L b - L a := by
    intro a b ha hb hab
    rw [hL_eq a b ha hb, intervalIntegral.integral_of_le hab]
    have hcon : ∫ _ in Ioc a b, (1 : ℝ) ∂volume ≤ ∫ τ in Ioc a b, φ τ :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hφ_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha.1 hb.2)))
        measurableSet_Ioc fun τ _ ↦ hφ_ge τ
    simpa [Real.volume_real_Ioc_of_le hab] using hcon
  have hL_cont : ContinuousOn L (Icc t T) := by
    have hcont := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (by rwa [uIcc_of_le htT.le] : IntegrableOn φ (uIcc t T))
    rwa [uIcc_of_le htT.le] at hcont
  have hL_t : L t = 0 := by simp [L]
  have hL_T : T - t ≤ L T := by
    have := hL_diff t T ⟨le_rfl, htT.le⟩ ⟨htT.le, le_rfl⟩ htT.le
    rwa [hL_t, sub_zero] at this
  let r : ℝ → ℝ := fun s ↦ sInf {τ ∈ Icc t T | s - t ≤ L τ}
  have hr_mem_and_inv : ∀ s ∈ Icc t T, r s ∈ Icc t T ∧ L (r s) = s - t := by
    intro s hs
    let S_s : Set ℝ := {τ ∈ Icc t T | s - t ≤ L τ}
    have hT_mem : T ∈ S_s := ⟨⟨htT.le, le_rfl⟩, by linarith [hs.2]⟩
    have hS_ne : S_s.Nonempty := ⟨T, hT_mem⟩
    have hS_bdd : BddBelow S_s := ⟨t, fun _ hτ ↦ hτ.1.1⟩
    have h_closed : IsClosed S_s := by
      have heq : S_s = Icc t T ∩ (Icc t T ∩ L ⁻¹' Ici (s - t)) := by
        ext τ; simp only [S_s, mem_inter_iff, mem_preimage, mem_Ici, mem_ofPred_eq]; tauto
      rw [heq]
      exact isClosed_Icc.inter (hL_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
    have hr_in : r s ∈ S_s := h_closed.csInf_mem hS_ne hS_bdd
    refine ⟨hr_in.1, le_antisymm ?_ hr_in.2⟩
    by_contra! hgt
    have h_exists : ∃ τ ∈ Icc t T, s - t < L τ ∧ τ < r s := by
      rcases hr_in.1.1.eq_or_lt with hrt | hrt
      · rw [← hrt, hL_t] at hgt; linarith [hs.1]
      · have hcont_at : ContinuousWithinAt L (Icc t T) (r s) := hL_cont (r s) hr_in.1
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcont_at
          ((L (r s) - (s - t)) / 2) (by linarith)
        set τ : ℝ := max t (r s - δ / 2)
        have hτ_mem : τ ∈ Icc t T :=
          ⟨le_max_left _ _, max_le htT.le (le_trans (by linarith) hr_in.1.2)⟩
        have hτ_lt : τ < r s := max_lt hrt (by linarith)
        have hdist : dist τ (r s) < δ := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith)]
          have : r s - δ / 2 ≤ τ := le_max_right _ _
          linarith
        have hL_ball := hball hτ_mem hdist
        rw [Real.dist_eq, abs_lt] at hL_ball
        exact ⟨τ, hτ_mem, by linarith, hτ_lt⟩
    obtain ⟨τ, hτ_mem, hτ_L, hτ_lt⟩ := h_exists
    exact absurd (csInf_le hS_bdd ⟨hτ_mem, hτ_L.le⟩) (not_le.mpr hτ_lt)
  have hr_mem : ∀ s ∈ Icc t T, r s ∈ Icc t T := fun s hs ↦ (hr_mem_and_inv s hs).1
  have hr_inv : ∀ s ∈ Icc t T, L (r s) = s - t := fun s hs ↦ (hr_mem_and_inv s hs).2
  have hr_t : r t = t := by
    have h1 := hr_inv t ⟨le_rfl, htT.le⟩
    rw [sub_self, ← hL_t] at h1
    have hdiff := hL_diff t (r t) ⟨le_rfl, htT.le⟩ (hr_mem t ⟨le_rfl, htT.le⟩)
      (hr_mem t ⟨le_rfl, htT.le⟩).1
    linarith [(hr_mem t ⟨le_rfl, htT.le⟩).1]
  have hr_lip : LipschitzOnWith 1 r (Icc t T) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s₁ hs₁ s₂ hs₂
    wlog hs12 : s₁ ≤ s₂ generalizing s₁ s₂
    · rw [dist_comm, dist_comm s₁ s₂]
      exact this s₂ hs₂ s₁ hs₁ (le_of_not_ge hs12)
    have hr12 : r s₁ ≤ r s₂ := by
      by_contra! hgt
      have hdiff := hL_diff (r s₂) (r s₁) (hr_mem s₂ hs₂) (hr_mem s₁ hs₁) hgt.le
      rw [hr_inv s₁ hs₁, hr_inv s₂ hs₂] at hdiff
      linarith
    have hdiff := hL_diff (r s₁) (r s₂) (hr_mem s₁ hs₁) (hr_mem s₂ hs₂) hr12
    rw [hr_inv s₁ hs₁, hr_inv s₂ hs₂] at hdiff
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (r s₁) (r s₂), abs_sub_comm s₁ s₂,
      abs_of_nonneg (sub_nonneg.mpr hr12), abs_of_nonneg (sub_nonneg.mpr hs12),
      NNReal.coe_one, one_mul]
    linarith
  let y₀ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ y (r s)
  let u₀ : ℝ → EuclideanSpace ℝ (Fin m) := fun s ↦ (φ (r s))⁻¹ • u (r s)
  have hu₀_norm : ∀ s, ‖u₀ s‖ ≤ 1 := by
    intro s
    dsimp [u₀, φ]
    have hpos : 0 < 1 + ‖u (r s)‖ := by positivity
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_le_one₀ hpos]
    linarith
  have hy_ac := (memW11_iff t T y).mp hy_w11 |>.1
  have h_inv_null : ∀ N : Set ℝ, volume N = 0 → volume {s ∈ Ioo t T | r s ∈ N} = 0 :=
    fun N hN ↦ preimage_null_of_arclength_inverse hφ_ge hφ_int hL_eq hr_mem hr_inv hN
  have hu_ae_eq := hu_meas.aestronglyMeasurable.ae_eq_mk
  let u_mk := hu_meas.aestronglyMeasurable.mk u
  have hu_mk_meas : Measurable u_mk :=
    hu_meas.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let r_clamp : ℝ → ℝ := fun s ↦ max t (min (r s) T)
  have hr_clamp_cont : ContinuousOn r_clamp (Icc t T) :=
    continuousOn_const.sup (hr_lip.continuousOn.inf continuousOn_const)
  have hr_clamp_meas : AEMeasurable r_clamp (volume.restrict (Icc t T)) :=
    hr_clamp_cont.aemeasurable measurableSet_Icc
  have hu_comp_meas : AEMeasurable (fun s ↦ u (r s)) (volume.restrict (Icc t T)) := by
    have h1 : AEMeasurable (fun s ↦ u_mk (r_clamp s)) (volume.restrict (Icc t T)) :=
      hu_mk_meas.comp_aemeasurable hr_clamp_meas
    refine h1.congr ?_
    have hnull_eq : volume {τ ∈ Icc t T | u_mk τ ≠ u τ} = 0 := by
      have hae : ∀ᵐ τ ∂volume.restrict (Icc t T), u_mk τ = u τ := hu_ae_eq.symm
      rw [ae_restrict_iff' measurableSet_Icc] at hae
      rw [← nonpos_iff_eq_zero]
      have hsub : {τ ∈ Icc t T | u_mk τ ≠ u τ} ⊆ {τ | ¬ (τ ∈ Icc t T → u_mk τ = u τ)} := by
        intro τ hτ h; exact hτ.2 (h hτ.1)
      exact (measure_mono hsub).trans (ae_iff.mp hae).le
    have hpre := h_inv_null _ hnull_eq
    rw [Filter.EventuallyEq, ← Measure.restrict_congr_set Ioo_ae_eq_Icc,
      ae_restrict_iff' measurableSet_Ioo]
    have h_not_in : ∀ᵐ s ∂volume, ¬ (s ∈ Ioo t T ∧ r s ∈ {τ ∈ Icc t T | u_mk τ ≠ u τ}) := by
      rw [ae_iff]; simpa only [not_not, mem_ofPred_eq] using hpre
    filter_upwards [h_not_in] with s hs hsIoo
    have hrs := hr_mem s (Ioo_subset_Icc_self hsIoo)
    have hclamp : r_clamp s = r s := by
      dsimp [r_clamp]; rw [min_eq_left hrs.2, max_eq_right hrs.1]
    rw [hclamp]
    by_contra hne
    exact hs ⟨hsIoo, hrs, hne⟩
  have hu₀_meas : AEMeasurable u₀ (volume.restrict (Icc t T)) := by
    have h_sc : AEMeasurable (fun s ↦ (φ (r s))⁻¹) (volume.restrict (Icc t T)) :=
      ((continuous_const.add continuous_norm).measurable.comp_aemeasurable hu_comp_meas).inv
    exact h_sc.smul hu_comp_meas
  have hN_L : volume {τ ∈ Icc t T | ¬ HasDerivAt L (φ τ) τ} = 0 := by
    have hae := hφ_ii.ae_hasDerivAt_integral
    rw [uIcc_of_le htT.le] at hae
    have hsub : {τ ∈ Icc t T | ¬ HasDerivAt L (φ τ) τ} ⊆
        {τ | ¬ (τ ∈ Icc t T → HasDerivAt L (φ τ) τ)} := by
      intro τ hτ h; exact hτ.2 (h hτ.1)
    have hzero : volume {τ | ¬ (τ ∈ Icc t T → HasDerivAt L (φ τ) τ)} = 0 := by
      rw [← ae_iff]
      filter_upwards [hae] with τ hτ hτI
      exact hτ hτI t ⟨le_rfl, htT.le⟩
    exact le_antisymm ((measure_mono hsub).trans hzero.le) bot_le
  have hN_y : volume {τ ∈ Icc t T | ¬ HasDerivAt y (b (y τ) (u τ)) τ} = 0 := by
    have hdiff := hy_ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
    rw [uIcc_of_le htT.le] at hdiff
    have hderiv := hy_deriv
    rw [ae_restrict_iff' measurableSet_Icc] at hderiv
    have h_ae : ∀ᵐ τ ∂volume, τ ∈ Icc t T → HasDerivAt y (b (y τ) (u τ)) τ := by
      filter_upwards [hdiff, hderiv] with τ hd he hτI
      rw [← he hτI]
      exact (hd hτI).hasDerivAt
    have hsub : {τ ∈ Icc t T | ¬ HasDerivAt y (b (y τ) (u τ)) τ} ⊆
        {τ | ¬ (τ ∈ Icc t T → HasDerivAt y (b (y τ) (u τ)) τ)} := by
      intro τ hτ h; exact hτ.2 (h hτ.1)
    exact le_antisymm ((measure_mono hsub).trans (ae_iff.mp h_ae).le) bot_le
  have hN_U : volume {τ ∈ Icc t T | u τ ∉ U} = 0 := by
    rw [ae_restrict_iff' measurableSet_Icc] at hu_U
    have hsub : {τ ∈ Icc t T | u τ ∉ U} ⊆ {τ | ¬ (τ ∈ Icc t T → u τ ∈ U)} := by
      intro τ hτ h; exact hτ.2 (h hτ.1)
    exact le_antisymm ((measure_mono hsub).trans (ae_iff.mp hu_U).le) bot_le
  have hr_ae_diff : ∀ᵐ s ∂volume, s ∈ Ioo t T → DifferentiableAt ℝ r s := by
    have hae := hr_lip.ae_differentiableWithinAt_real measurableSet_Icc
    rw [ae_restrict_iff' measurableSet_Icc] at hae
    filter_upwards [hae] with s hs hsIoo
    exact (hs (Ioo_subset_Icc_self hsIoo)).differentiableAt (Icc_mem_nhds hsIoo.1 hsIoo.2)
  have h_bad_L : volume {s ∈ Ioo t T | r s ∈ {τ ∈ Icc t T | ¬ HasDerivAt L (φ τ) τ}} = 0 :=
    h_inv_null _ hN_L
  have h_bad_y :
      volume {s ∈ Ioo t T | r s ∈ {τ ∈ Icc t T | ¬ HasDerivAt y (b (y τ) (u τ)) τ}} = 0 :=
    h_inv_null _ hN_y
  have h_bad_U : volume {s ∈ Ioo t T | r s ∈ {τ ∈ Icc t T | u τ ∉ U}} = 0 :=
    h_inv_null _ hN_U
  have hy₀_deriv_ae : ∀ᵐ s ∂volume.restrict (Icc t T), deriv y₀ s = b (y₀ s) (u₀ s) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc, ae_restrict_iff' measurableSet_Ioo]
    have hL_ok : ∀ᵐ s ∂volume,
        ¬ (s ∈ Ioo t T ∧ r s ∈ {τ ∈ Icc t T | ¬ HasDerivAt L (φ τ) τ}) := by
      rw [ae_iff]; simpa only [not_not, mem_ofPred_eq] using h_bad_L
    have hy_ok : ∀ᵐ s ∂volume,
        ¬ (s ∈ Ioo t T ∧ r s ∈ {τ ∈ Icc t T | ¬ HasDerivAt y (b (y τ) (u τ)) τ}) := by
      rw [ae_iff]; simpa only [not_not, mem_ofPred_eq] using h_bad_y
    filter_upwards [hr_ae_diff, hL_ok, hy_ok] with s hdr hLs hys hsIoo
    have hrs := hr_mem s (Ioo_subset_Icc_self hsIoo)
    have hdr_s : HasDerivAt r (deriv r s) s := (hdr hsIoo).hasDerivAt
    have hL_at : HasDerivAt L (φ (r s)) (r s) := by
      by_contra hnot
      exact hLs ⟨hsIoo, hrs, hnot⟩
    have hy_at : HasDerivAt y (b (y (r s)) (u (r s))) (r s) := by
      by_contra hnot
      exact hys ⟨hsIoo, hrs, hnot⟩
    have hcomp_L : HasDerivAt (L ∘ r) (φ (r s) * deriv r s) s := by
      simpa [smul_eq_mul, mul_comm] using hL_at.comp s hdr_s
    have hcomp_id : HasDerivAt (L ∘ r) 1 s := by
      have hev : (L ∘ r) =ᶠ[𝓝 s] fun s' ↦ s' - t := by
        filter_upwards [Ioo_mem_nhds hsIoo.1 hsIoo.2] with s' hs'
        exact hr_inv s' (Ioo_subset_Icc_self hs')
      have hd1 : HasDerivAt (fun s' : ℝ ↦ s' - t) 1 s := (hasDerivAt_id s).sub_const t
      exact hd1.congr_of_eventuallyEq hev
    have hmul1 : φ (r s) * deriv r s = 1 := hcomp_L.unique hcomp_id
    have hdr_val : deriv r s = (φ (r s))⁻¹ := eq_inv_of_mul_eq_one_right hmul1
    have hy₀_at : HasDerivAt y₀ (deriv r s • b (y (r s)) (u (r s))) s := hy_at.scomp s hdr_s
    rw [hy₀_at.deriv, hdr_val, ← map_smul]
  have hu₀_U_ae : ∀ᵐ s ∂volume.restrict (Icc t T), u₀ s ∈ U := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc, ae_restrict_iff' measurableSet_Ioo]
    have hU_ok : ∀ᵐ s ∂volume,
        ¬ (s ∈ Ioo t T ∧ r s ∈ {τ ∈ Icc t T | u τ ∉ U}) := by
      rw [ae_iff]; simpa only [not_not, mem_ofPred_eq] using h_bad_U
    filter_upwards [hU_ok] with s hUs hsIoo
    have hrs := hr_mem s (Ioo_subset_Icc_self hsIoo)
    have hu_in : u (r s) ∈ U := by
      by_contra hnot
      exact hUs ⟨hsIoo, hrs, hnot⟩
    exact (isControlCone_iff U).mp hU (u (r s)) hu_in (φ (r s))⁻¹
      (inv_pos.mpr (by linarith [hφ_ge (r s)]))
  have hy_cont : ContinuousOn y (Icc t T) := hy_w11.continuousOn
  obtain ⟨K_y, hKy_spec⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
  have hKy_nn : 0 ≤ K_y := (norm_nonneg (y t)).trans (hKy_spec t ⟨le_rfl, htT.le⟩)
  have hy_lip_const : ∀ s₁ ∈ Icc t T, ∀ s₂ ∈ Icc t T, s₁ ≤ s₂ →
      ‖y₀ s₂ - y₀ s₁‖ ≤ θ * (1 + K_y) * (s₂ - s₁) := by
    intro s₁ hs₁ s₂ hs₂ hs12
    have hrs12 : r s₁ ≤ r s₂ := by
      by_contra! hgt
      have hdiff := hL_diff (r s₂) (r s₁) (hr_mem s₂ hs₂) (hr_mem s₁ hs₁) hgt.le
      rw [hr_inv s₁ hs₁, hr_inv s₂ hs₂] at hdiff
      linarith
    have hsub_I : uIcc (r s₁) (r s₂) ⊆ uIcc t T :=
      uIcc_subset_uIcc (by rw [uIcc_of_le htT.le]; exact hr_mem s₁ hs₁)
        (by rw [uIcc_of_le htT.le]; exact hr_mem s₂ hs₂)
    have hftc : ∫ τ in (r s₁)..(r s₂), deriv y τ = y₀ s₂ - y₀ s₁ :=
      (hy_ac.mono hsub_I).integral_deriv_eq_sub_of_finiteDimensional
    rw [← hftc]
    have hnorm_le : ‖∫ τ in (r s₁)..(r s₂), deriv y τ‖ ≤
        ∫ τ in (r s₁)..(r s₂), θ * (1 + K_y) * φ τ := by
      have hi1 : IntervalIntegrable (deriv y) volume (r s₁) (r s₂) :=
        (hy_ac.mono hsub_I).intervalIntegrable_deriv_of_finiteDimensional
      have hi2 : IntervalIntegrable (fun τ ↦ θ * (1 + K_y) * φ τ) volume (r s₁) (r s₂) :=
        (hφ_ii.mono_set (by
          rw [uIcc_of_le htT.le, uIcc_of_le hrs12]
          exact Icc_subset_Icc (hr_mem s₁ hs₁).1 (hr_mem s₂ hs₂).2)).const_mul _
      refine (intervalIntegral.norm_integral_le_integral_norm hrs12).trans ?_
      refine intervalIntegral.integral_mono_ae_restrict hrs12 hi1.norm hi2 ?_
      have hsub_icc : Icc (r s₁) (r s₂) ⊆ Icc t T :=
        Icc_subset_Icc (hr_mem s₁ hs₁).1 (hr_mem s₂ hs₂).2
      have hd_sub := ae_restrict_of_ae_restrict_of_subset hsub_icc hy_deriv
      filter_upwards [hd_sub, ae_restrict_mem measurableSet_Icc] with τ hτd hτI
      rw [hτd]
      have h_op := ContinuousLinearMap.le_opNorm (b (y τ)) (u τ)
      have h_b := hb_lg (y τ)
      have h_y := hKy_spec τ (hsub_icc hτI)
      have h_mul1 : ‖b (y τ)‖ * ‖u τ‖ ≤ (θ * (1 + K_y)) * ‖u τ‖ :=
        mul_le_mul_of_nonneg_right (h_b.trans (mul_le_mul_of_nonneg_left (by linarith) hθ))
          (norm_nonneg _)
      have h_mul2 : (θ * (1 + K_y)) * ‖u τ‖ ≤ θ * (1 + K_y) * φ τ :=
        mul_le_mul_of_nonneg_left (by dsimp [φ]; linarith) (by positivity)
      exact h_op.trans (h_mul1.trans h_mul2)
    have heq_int : ∫ τ in (r s₁)..(r s₂), θ * (1 + K_y) * φ τ =
        θ * (1 + K_y) * (L (r s₂) - L (r s₁)) := by
      rw [intervalIntegral.integral_const_mul, hL_eq (r s₁) (r s₂) (hr_mem s₁ hs₁) (hr_mem s₂ hs₂)]
    rw [heq_int, hr_inv s₁ hs₁, hr_inv s₂ hs₂, show s₂ - t - (s₁ - t) = s₂ - s₁ by ring] at hnorm_le
    exact hnorm_le
  have hy₀_lip : LipschitzOnWith (Real.toNNReal (θ * (1 + K_y))) y₀ (Icc t T) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s₁ hs₁ s₂ hs₂
    wlog hs12 : s₁ ≤ s₂ generalizing s₁ s₂
    · rw [dist_comm, dist_comm s₁ s₂]
      exact this s₂ hs₂ s₁ hs₁ (le_of_not_ge hs12)
    rw [dist_eq_norm, norm_sub_rev, Real.dist_eq, abs_sub_comm s₁ s₂,
      abs_of_nonneg (sub_nonneg.mpr hs12), Real.coe_toNNReal _ (by positivity)]
    exact hy_lip_const s₁ hs₁ s₂ hs₂ hs12
  have hy₀_ac : AbsolutelyContinuousOnInterval y₀ t T := by
    rw [← uIcc_of_le htT.le] at hy₀_lip
    exact hy₀_lip.absolutelyContinuousOnInterval
  have hy₀_gron : ∀ s ∈ Icc t T, ‖y₀ s‖ ≤ (1 + ‖x‖) * Real.exp (θ * (T - t₀)) := by
    let ψ : ℝ → ℝ := fun s ↦ 1 + ‖x‖ + ‖y₀ s - x‖
    have hψ_nn : 0 ≤ᵐ[volume.restrict (Ioo t T)] ψ :=
      Eventually.of_forall fun s ↦ by dsimp [ψ]; positivity
    have hψ_cont : ContinuousOn ψ (Icc t T) :=
      (continuousOn_const.add (hy₀_ac.continuousOn.mono Icc_subset_uIcc |>.sub
        continuousOn_const |>.norm))
    obtain ⟨M_ψ, hM_ψ⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ_cont
    have hψ_bdd : ∃ M, ∀ᵐ s ∂volume.restrict (Ioo t T), ψ s ≤ M :=
      ⟨M_ψ, by
        rw [ae_restrict_iff' measurableSet_Ioo]
        exact Eventually.of_forall fun s hs ↦
          (le_abs_self _).trans (hM_ψ s (Ioo_subset_Icc_self hs))⟩
    have hw_int : IntegrableOn (fun _ : ℝ ↦ θ) (Ioo t T) volume :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hψ_ineq : ∀ s ∈ Icc t T, ψ s ≤ (1 + ‖x‖) + ∫ r in Ioo t s, θ * ψ r := by
      intro s hs
      have hsub : uIcc t s ⊆ uIcc t T := by
        rw [uIcc_of_le hs.1, uIcc_of_le htT.le]; exact Icc_subset_Icc_right hs.2
      have hftc : ∫ r in t..s, deriv y₀ r = y₀ s - x := by
        have h := (hy₀_ac.mono hsub).integral_deriv_eq_sub_of_finiteDimensional
        simpa [y₀, hr_t, hy_t] using h
      have hnorm : ‖y₀ s - x‖ ≤ ∫ r in Ioo t s, θ * ψ r := by
        rw [← hftc]
        have hi1 : IntervalIntegrable (deriv y₀) volume t s :=
          (hy₀_ac.mono hsub).intervalIntegrable_deriv_of_finiteDimensional
        have hi2 : IntervalIntegrable (fun r ↦ θ * ψ r) volume t s :=
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
            (hψ_cont.mono (Icc_subset_Icc_right hs.2)).integrableOn_Icc).const_mul θ
        have h1 : ‖∫ r in t..s, deriv y₀ r‖ ≤ ∫ r in t..s, θ * ψ r := by
          refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
          refine intervalIntegral.integral_mono_ae_restrict hs.1 hi1.norm hi2 ?_
          have hd_sub := ae_restrict_of_ae_restrict_of_subset
            (Icc_subset_Icc_right hs.2) hy₀_deriv_ae
          filter_upwards [hd_sub, ae_restrict_mem measurableSet_Icc] with r hr_d hrI
          rw [hr_d]
          have h_op := ContinuousLinearMap.le_opNorm (b (y₀ r)) (u₀ r)
          have h_b := hb_lg (y₀ r)
          have h_u := hu₀_norm r
          have h_y : 1 + ‖y₀ r‖ ≤ ψ r := by
            dsimp [ψ]; linarith [norm_sub_norm_le (y₀ r) x, norm_sub_rev (y₀ r) x]
          have h1' : ‖b (y₀ r)‖ * ‖u₀ r‖ ≤ θ * (1 + ‖y₀ r‖) := by
            calc ‖b (y₀ r)‖ * ‖u₀ r‖ ≤ ‖b (y₀ r)‖ * 1 :=
                  mul_le_mul_of_nonneg_left h_u (norm_nonneg _)
              _ = ‖b (y₀ r)‖ := mul_one _
              _ ≤ θ * (1 + ‖y₀ r‖) := h_b
          exact h_op.trans (h1'.trans (mul_le_mul_of_nonneg_left h_y hθ))
        have h2 : ∫ r in t..s, θ * ψ r = ∫ r in Ioo t s, θ * ψ r := by
          rw [intervalIntegral.integral_of_le hs.1, integral_Ioc_eq_integral_Ioo]
        exact h1.trans_eq h2
      dsimp [ψ]; linarith
    have hgron := ae_le_mul_exp_of_ae_le_add_setIntegral (by positivity : 0 ≤ 1 + ‖x‖)
      hψ_nn hψ_bdd hw_int (by
        rw [ae_restrict_iff' measurableSet_Ioo]
        exact Eventually.of_forall fun s hs ↦ hψ_ineq s (Ioo_subset_Icc_self hs))
    have hψ_all : ∀ s ∈ Icc t T, ψ s ≤ (1 + ‖x‖) * Real.exp (θ * (T - t₀)) := by
      have h_rhs : ∀ s ∈ Ioo t T,
          (1 + ‖x‖) * Real.exp (∫ _ in Ioo t s, max θ 0) ≤
            (1 + ‖x‖) * Real.exp (θ * (T - t₀)) := by
        intro s hs
        rw [max_eq_left hθ, setIntegral_const, Real.volume_real_Ioo_of_le hs.1.le, smul_eq_mul,
          mul_comm (s - t)]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith [hs.2]) hθ
      have hae_bound : ∀ᵐ s ∂volume.restrict (Ioo t T),
          ψ s ≤ (1 + ‖x‖) * Real.exp (θ * (T - t₀)) := by
        filter_upwards [hgron, ae_restrict_mem measurableSet_Ioo] with s hs_g hsI
        exact hs_g.trans (h_rhs s hsI)
      intro s hs
      by_contra! hlt
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hψ_cont s hs)
        ((ψ s - (1 + ‖x‖) * Real.exp (θ * (T - t₀))) / 2) (by linarith)
      have hsub_ne : (Ioo (max t (s - δ)) (min T (s + δ))).Nonempty := by
        refine ⟨(max t (s - δ) + min T (s + δ)) / 2, ?_⟩
        have hltm : max t (s - δ) < min T (s + δ) := by
          simp only [lt_min_iff, max_lt_iff]
          exact ⟨⟨htT, by linarith [hs.2]⟩, ⟨by linarith [hs.1], by linarith⟩⟩
        exact ⟨by linarith, by linarith⟩
      have hvol_pos : 0 < volume (Ioo (max t (s - δ)) (min T (s + δ))) := by
        rw [Real.volume_Ioo, ENNReal.ofReal_pos]
        simp only [sub_pos, lt_min_iff, max_lt_iff]
        exact ⟨⟨htT, by linarith [hs.2]⟩, ⟨by linarith [hs.1], by linarith⟩⟩
      have hsub_Ioo : Ioo (max t (s - δ)) (min T (s + δ)) ⊆ Ioo t T :=
        fun z hz ↦ ⟨(le_max_left _ _).trans_lt hz.1, hz.2.trans_le (min_le_left _ _)⟩
      have h_ex_pt : ∃ z ∈ Ioo (max t (s - δ)) (min T (s + δ)),
          ψ z ≤ (1 + ‖x‖) * Real.exp (θ * (T - t₀)) := by
        by_contra hnone
        push Not at hnone
        have hae_not : ∀ᵐ z ∂volume.restrict (Ioo t T),
            z ∉ Ioo (max t (s - δ)) (min T (s + δ)) := by
          filter_upwards [hae_bound] with z hz hmem
          exact not_le_of_gt (hnone z hmem) hz
        have hvol0 : volume (Ioo (max t (s - δ)) (min T (s + δ))) = 0 := by
          have heq : Ioo (max t (s - δ)) (min T (s + δ)) =
              {z | ¬ z ∉ Ioo (max t (s - δ)) (min T (s + δ))} ∩ Ioo t T := by
            ext z; simp only [mem_inter_iff, mem_ofPred_eq, not_not, iff_self_and]
            exact fun h ↦ hsub_Ioo h
          have hs_meas : MeasurableSet {z | ¬ z ∉ Ioo (max t (s - δ)) (min T (s + δ))} := by
            have heq_set : {z | ¬ z ∉ Ioo (max t (s - δ)) (min T (s + δ))} =
                Ioo (max t (s - δ)) (min T (s + δ)) := by
              ext z; simp only [mem_ofPred_eq, not_not]
            rw [heq_set]
            exact measurableSet_Ioo
          rw [heq, ← Measure.restrict_apply hs_meas]
          exact ae_iff.mp hae_not
        exact hvol_pos.ne' hvol0
      obtain ⟨z, hz, hz_le⟩ := h_ex_pt
      have hdist : dist z s < δ := by
        rw [Real.dist_eq, abs_sub_lt_iff]
        exact ⟨by linarith [hz.2, min_le_right T (s + δ)],
          by linarith [hz.1, le_max_right t (s - δ)]⟩
      have hball_z := hball (Ioo_subset_Icc_self (hsub_Ioo hz)) hdist
      rw [Real.dist_eq, abs_lt] at hball_z
      linarith
    intro s hs
    have h1 := hψ_all s hs
    have h2 : ‖y₀ s‖ ≤ ψ s := by
      dsimp [ψ]
      have htr : ‖y₀ s‖ ≤ ‖x‖ + ‖y₀ s - x‖ := by
        simpa [add_comm] using norm_add_le (y₀ s - x) x
      linarith
    exact h2.trans h1
  have hy₀_w11 : MemW11 t T y₀ := by
    rw [memW11_iff]
    exact ⟨hy₀_ac, memLp_one_iff_integrable.mpr
      ((intervalIntegrable_iff_integrableOn_Icc_of_le htT.le).mp
        hy₀_ac.intervalIntegrable_deriv_of_finiteDimensional)⟩
  have hcost₀_lt : bolzaCost t T Λ g y₀ u₀ < ⊤ := by
    let R_y : ℝ := (1 + ‖x‖) * Real.exp (θ * (T - t₀))
    have hRy_nn : 0 ≤ R_y := by positivity
    obtain ⟨M_Λ, _, hM_Λ⟩ := hbnd (R_y + 1) (by linarith)
    have hM : ∀ s ∈ Icc t T, |(Λ s (y₀ s) (u₀ s)).toReal| ≤ M_Λ := fun s hs ↦
      hM_Λ s (Icc_subset_Icc_left ht₀t hs) (y₀ s) (u₀ s) (add_le_add (hy₀_gron s hs) (hu₀_norm s))
    have hfin_t : ∀ s ∈ Icc t T, Λ s (y₀ s) (u₀ s) < ⊤ := fun s hs ↦
      hfin s (Icc_subset_Icc_left ht₀t hs) (y₀ s) (u₀ s)
    have hcost_le := (erealSetIntegral_and_bolzaCost_bounded ht₀t htT.le hnb hmeas
      hy₀_w11.continuousOn hu₀_meas hM hfin_t (hg_bot (y₀ T)) (hg_top (y₀ T))).2
    exact lt_of_le_of_lt hcost_le (EReal.coe_lt_top _)
  exact ⟨y₀, u₀, (isBolzaAdmissible_iff ..).mpr ⟨hy₀_w11, hu₀_meas, hy₀_deriv_ae,
    by simp [y₀, hr_t, hy_t], hu₀_U_ae, fun _ _ ↦ mem_univ _, hcost₀_lt⟩,
    fun s _ ↦ hu₀_norm s, hy₀_gron⟩

end ArclengthReparametrization

section UniformCostBounds

variable {n m : ℕ}

private lemma bounded_on_closedBall_of_locallyBounded
    {g : EuclideanSpace ℝ (Fin n) → EReal}
    (hg_loc : ∀ z₀ : EuclideanSpace ℝ (Fin n), ∃ r > 0, ∃ M : ℝ, 0 ≤ M ∧
      ∀ z ∈ Metric.ball z₀ r, |(g z).toReal| ≤ M)
    (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ ≤ R → |(g z).toReal| ≤ M := by
  classical
  choose r hr M hM hM_ball using hg_loc
  have hcov : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ⊆
      ⋃ z₀ : EuclideanSpace ℝ (Fin n), Metric.ball z₀ (r z₀) :=
    fun z _ ↦ mem_iUnion.mpr ⟨z, Metric.mem_ball_self (hr z)⟩
  obtain ⟨s, hs⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).elim_finite_subcover
    (fun z₀ ↦ Metric.ball z₀ (r z₀)) (fun _ ↦ Metric.isOpen_ball) hcov
  let B_g : ℝ := if hs_ne : s.Nonempty then s.sup' hs_ne (fun z₀ ↦ max 0 (M z₀)) else 0
  have hBg_nn : 0 ≤ B_g := by
    dsimp [B_g]
    split_ifs with hs_ne
    · obtain ⟨z₀, hz₀⟩ := hs_ne
      exact (le_max_left 0 (M z₀)).trans (Finset.le_sup' (fun z ↦ max 0 (M z)) hz₀)
    · exact le_rfl
  refine ⟨B_g, hBg_nn, fun z hz ↦ ?_⟩
  have hz_mem : z ∈ ⋃ z₀ ∈ s, Metric.ball z₀ (r z₀) :=
    hs (by simpa [Metric.mem_closedBall] using hz)
  simp only [mem_iUnion, exists_prop] at hz_mem
  rcases hz_mem with ⟨z₀, hz₀s, hz_ball⟩
  have hs_ne : s.Nonempty := ⟨z₀, hz₀s⟩
  simp only [B_g, hs_ne, ↓reduceDIte]
  exact (hM_ball z₀ z hz_ball).trans
    ((le_max_right 0 (M z₀)).trans (Finset.le_sup' (fun w ↦ max 0 (M w)) hz₀s))

/-- **Uniform upper bound on running cost (Case 1 — Calculus of variations)**:
under `BasicAssumptions` with $b \equiv \mathrm{id}$, $\mathcal{U} = \mathbb{R}^n$, convex
$\mathcal{S}$, finite locally bounded $\Lambda$, and $g$ bounded from below on $\mathcal{S}$,
every global minimizer $(y_*, u_*)$ with initial time $t \in [t_0, \delta]$ ($\delta < T$) and
initial state $x \in \overline{B}_{\delta_*}^n(x_*)$ satisfies
$\int_t^T \Lambda(s, y_*(s), u_*(s))\,ds \le B$ for a uniform constant $B \ge 0$ depending only
on $\delta, \delta_*, x_*$ (and problem data). -/
theorem integral_cost_uniform_bound_case1 {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EReal}
    {S : Set (EuclideanSpace ℝ (Fin n))} {g : EuclideanSpace ℝ (Fin n) → EReal}
    {θ α d δ δ_star : ℝ} {x_star : EuclideanSpace ℝ (Fin n)}
    (hb : BasicAssumptions t₀ T Λ (fun _ ↦ ContinuousLinearMap.id ℝ _) univ S g θ α d)
    (hfin : ∀ s ∈ Icc t₀ T, ∀ y u, Λ s y u < ⊤)
    (hbnd : ∀ C ≥ 0, ∃ M ≥ 0, ∀ s ∈ Icc t₀ T,
      ∀ (y u : EuclideanSpace ℝ (Fin n)), ‖y‖ + ‖u‖ ≤ C → |(Λ s y u).toReal| ≤ M)
    (hS_conv : Convex ℝ S)
    (hg_lb : ∃ m_g : ℝ, ∀ z ∈ S, (m_g : EReal) ≤ g z)
    (hδ : δ ∈ Ico t₀ T) (hδ_star : 0 ≤ δ_star) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ Icc t₀ δ, ∀ x ∈ Metric.closedBall x_star δ_star,
      ∀ (y_star u_star : ℝ → EuclideanSpace ℝ (Fin n)),
        IsBolzaMin t T Λ (fun _ ↦ ContinuousLinearMap.id ℝ _) univ S g x y_star u_star →
        erealSetIntegral (fun s ↦ Λ s (y_star s) (u_star s)) t T ≤ (B : EReal) := by
  rcases (basicAssumptions_iff ..).mp hb with
    ⟨ht₀T, hnb, hmeas, _, _, _, ⟨x₀, hx₀S⟩, _, hg_bot, _, hlg, hex_adm⟩
  obtain ⟨yₐ, uₐ, hadmₐ⟩ := hex_adm t₀ ⟨le_rfl, ht₀T.le⟩ x₀ hx₀S
  set z₀ : EuclideanSpace ℝ (Fin n) := yₐ T
  have hz₀S : z₀ ∈ S := (isBolzaAdmissible_iff ..).mp hadmₐ |>.2.2.2.2.2.1 T ⟨ht₀T.le, le_rfl⟩
  have hz₀_top : g z₀ < ⊤ := by
    have hcost_lt : bolzaCost t₀ T Λ g yₐ uₐ < ⊤ :=
      (isBolzaAdmissible_iff ..).mp hadmₐ |>.2.2.2.2.2.2
    rw [bolzaCost_def] at hcost_lt
    rcases (hasLinearGrowthBelow_iff t₀ T Λ univ α d).mp hlg with ⟨hα, _, hlg_ae0⟩
    have hneg_lt : ∫⁻ s in Icc t₀ T, (-Λ s (yₐ s) (uₐ s)).toENNReal ∂volume < ⊤ := by
      have hle : ∫⁻ s in Icc t₀ T, (-Λ s (yₐ s) (uₐ s)).toENNReal ∂volume ≤
          ∫⁻ _ in Icc t₀ T, ENNReal.ofReal d ∂volume := by
        refine lintegral_mono_ae ?_
        filter_upwards [hlg_ae0] with s hs
        have hbd : ((-d : ℝ) : EReal) ≤ Λ s (yₐ s) (uₐ s) :=
          (EReal.coe_le_coe_iff.mpr (by linarith [mul_nonneg hα.le (norm_nonneg (uₐ s))])).trans
            (hs (yₐ s) (uₐ s) (mem_univ _))
        have hneg : -Λ s (yₐ s) (uₐ s) ≤ (d : EReal) := by
          simpa [EReal.neg_le_neg_iff] using EReal.neg_le_neg_iff.mpr hbd
        simpa [EReal.real_coe_toENNReal] using EReal.toENNReal_le_toENNReal hneg
      refine lt_of_le_of_lt hle ?_
      rw [setLIntegral_const, Real.volume_Icc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hne_bot := erealSetIntegral_ne_bot hneg_lt
    by_contra! htop
    rw [top_le_iff.mp htop, EReal.add_top_of_ne_bot hne_bot] at hcost_lt
    exact (lt_irrefl ⊤) hcost_lt
  obtain ⟨m_g, hm_g⟩ := hg_lb
  set R_y : ℝ := max (‖x_star‖ + δ_star) ‖z₀‖
  have hTδ : 0 < T - δ := sub_pos.mpr hδ.2
  set R_u : ℝ := (‖z₀‖ + ‖x_star‖ + δ_star) / (T - δ)
  have hRy_nn : 0 ≤ R_y := le_trans (norm_nonneg _) (le_max_right _ _)
  have hRu_nn : 0 ≤ R_u := div_nonneg (by positivity) hTδ.le
  obtain ⟨M_Λ, hMΛ_nn, hM_Λ⟩ := hbnd (R_y + R_u) (by linarith)
  set C : ℝ := max 0 M_Λ * (T - t₀) + (g z₀).toReal
  refine ⟨max 0 (C - m_g), le_max_left 0 _, fun t ht x hx y_star u_star hmin ↦ ?_⟩
  have htT : t < T := lt_of_le_of_lt ht.2 hδ.2
  have hTt_pos : 0 < T - t := sub_pos.mpr htT
  have hx_norm : ‖x‖ ≤ ‖x_star‖ + δ_star := by
    have h1 : dist x x_star ≤ δ_star := Metric.mem_closedBall.mp hx
    rw [dist_eq_norm] at h1
    calc ‖x‖ = ‖(x - x_star) + x_star‖ := by abel_nf
      _ ≤ ‖x - x_star‖ + ‖x_star‖ := norm_add_le _ _
      _ ≤ ‖x_star‖ + δ_star := by linarith
  have hxS : x ∈ S := by
    have hadm_star := ((isBolzaMin_iff ..).mp hmin).1
    have hyt : y_star t = x := ((isBolzaAdmissible_iff ..).mp hadm_star).2.2.2.1
    rw [← hyt]
    exact ((isBolzaAdmissible_iff ..).mp hadm_star).2.2.2.2.2.1 t ⟨le_rfl, htT.le⟩
  set v₀ : EuclideanSpace ℝ (Fin n) := (T - t)⁻¹ • (z₀ - x)
  let y₀ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ x + (s - t) • v₀
  let u₀ : ℝ → EuclideanSpace ℝ (Fin n) := fun _ ↦ v₀
  have hy₀_mem : ∀ s ∈ Icc t T, y₀ s ∈ S := by
    intro s hs
    set lam : ℝ := (s - t) / (T - t)
    have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hs.1) hTt_pos.le
    have hlam1 : lam ≤ 1 := (div_le_one hTt_pos).mpr (sub_le_sub_right hs.2 t)
    have heq : y₀ s = (1 - lam) • x + lam • z₀ := by
      dsimp only [y₀, v₀, lam]
      rw [smul_smul, div_eq_mul_inv, sub_smul, one_smul, smul_sub]
      abel
    rw [heq]
    exact hS_conv hxS hz₀S (by linarith) hlam0 (by linarith)
  have hy₀_norm : ∀ s ∈ Icc t T, ‖y₀ s‖ ≤ R_y := by
    intro s hs
    set lam : ℝ := (s - t) / (T - t)
    have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hs.1) hTt_pos.le
    have hlam1 : lam ≤ 1 := (div_le_one hTt_pos).mpr (sub_le_sub_right hs.2 t)
    have heq : y₀ s = (1 - lam) • x + lam • z₀ := by
      dsimp only [y₀, v₀, lam]
      rw [smul_smul, div_eq_mul_inv, sub_smul, one_smul, smul_sub]
      abel
    rw [heq]
    calc ‖(1 - lam) • x + lam • z₀‖ ≤ ‖(1 - lam) • x‖ + ‖lam • z₀‖ := norm_add_le _ _
      _ = (1 - lam) * ‖x‖ + lam * ‖z₀‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hlam0]
      _ ≤ (1 - lam) * R_y + lam * R_y :=
          add_le_add (mul_le_mul_of_nonneg_left (hx_norm.trans (le_max_left _ _)) (by linarith))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hlam0)
      _ = R_y := by ring
  have hv₀_norm : ‖v₀‖ ≤ R_u := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hTt_pos.le), inv_mul_eq_div]
    calc ‖z₀ - x‖ / (T - t) ≤ (‖z₀‖ + ‖x‖) / (T - t) :=
          div_le_div_of_nonneg_right (norm_sub_le _ _) hTt_pos.le
      _ ≤ (‖z₀‖ + ‖x_star‖ + δ_star) / (T - t) :=
          div_le_div_of_nonneg_right (by linarith) hTt_pos.le
      _ ≤ (‖z₀‖ + ‖x_star‖ + δ_star) / (T - δ) :=
          div_le_div_of_nonneg_left (by positivity) hTδ (by linarith [ht.2])
  have hy₀_deriv : ∀ s, HasDerivAt y₀ v₀ s := fun s ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ (r - t) • v₀) ((1 : ℝ) • v₀) s :=
      ((hasDerivAt_id s).sub_const t).smul_const v₀
    simpa [y₀, one_smul] using h1.const_add x
  have hy₀_lip : LipschitzWith (Real.toNNReal ‖v₀‖) y₀ := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro s₁ s₂
    rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ (norm_nonneg _)]
    have hsub : y₀ s₁ - y₀ s₂ = (s₁ - s₂) • v₀ := by
      dsimp only [y₀]; rw [add_sub_add_left_eq_sub, ← sub_smul, sub_sub_sub_cancel_right]
    rw [hsub, norm_smul, Real.norm_eq_abs, mul_comm]
  have hy₀_w11 : MemW11 t T y₀ := by
    rw [memW11_iff]
    refine ⟨hy₀_lip.lipschitzOnWith.absolutelyContinuousOnInterval, ?_⟩
    rw [show deriv y₀ = fun _ ↦ v₀ from funext fun s ↦ (hy₀_deriv s).deriv]
    have : IsFiniteMeasure (volume.restrict (Icc t T)) := ⟨by simp⟩
    exact memLp_const v₀
  have hM : ∀ s ∈ Icc t T, |(Λ s (y₀ s) (u₀ s)).toReal| ≤ M_Λ := fun s hs ↦
    hM_Λ s (Icc_subset_Icc_left ht.1 hs) (y₀ s) (u₀ s) (add_le_add (hy₀_norm s hs) hv₀_norm)
  have hfin_t : ∀ s ∈ Icc t T, Λ s (y₀ s) (u₀ s) < ⊤ := fun s hs ↦
    hfin s (Icc_subset_Icc_left ht.1 hs) (y₀ s) (u₀ s)
  have hy₀_T : y₀ T = z₀ := by
    dsimp only [y₀, v₀]
    rw [← mul_smul, mul_inv_cancel₀ hTt_pos.ne', one_smul]
    abel
  have hcost_le := (erealSetIntegral_and_bolzaCost_bounded ht.1 htT.le hnb hmeas
    hy₀_w11.continuousOn measurable_const.aemeasurable hM hfin_t (hy₀_T ▸ hg_bot z₀)
    (hy₀_T ▸ hz₀_top)).2
  rw [hy₀_T] at hcost_le
  have hadm₀ : IsBolzaAdmissible t T Λ (fun _ ↦ ContinuousLinearMap.id ℝ _) univ S g x y₀ u₀ := by
    rw [isBolzaAdmissible_iff]
    refine ⟨hy₀_w11, measurable_const.aemeasurable,
      Eventually.of_forall fun s ↦ by simp [(hy₀_deriv s).deriv, u₀],
      by simp [y₀], Eventually.of_forall fun _ ↦ mem_univ _, hy₀_mem,
      lt_of_le_of_lt hcost_le (EReal.coe_lt_top _)⟩
  have hy_star_T : y_star T ∈ S :=
    (isBolzaAdmissible_iff ..).mp (((isBolzaMin_iff ..).mp hmin).1) |>.2.2.2.2.2.1 T
      ⟨htT.le, le_rfl⟩
  exact integral_cost_le_of_isBolzaMin_competitor hmin hadm₀ hcost_le (hm_g (y_star T) hy_star_T)

/-- **Uniform upper bound on running cost (Case 2 — Real-valued locally bounded $g$)**:
under `BasicAssumptions` with finite locally bounded $\Lambda$, real-valued locally bounded $g$
bounded from below, and either $0 \in \mathcal{U}$ or $\mathcal{S} = \mathbb{R}^n$, every global
minimizer $(y_*, u_*)$ with initial time $t \in [t_0, \delta]$ ($\delta < T$) and initial state
$x \in \overline{B}_{\delta_*}^n(x_*)$ satisfies
$\int_t^T \Lambda(s, y_*(s), u_*(s))\,ds \le B$ for a uniform constant $B \ge 0$ depending only
on $\delta, \delta_*, x_*$ (and problem data). -/
theorem integral_cost_uniform_bound_case2 {t₀ T : ℝ}
    {Λ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EReal}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))} {S : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EReal}
    {θ α d δ δ_star : ℝ} {x_star : EuclideanSpace ℝ (Fin n)}
    (hb : BasicAssumptions t₀ T Λ b U S g θ α d)
    (hfin : ∀ s ∈ Icc t₀ T, ∀ y u, Λ s y u < ⊤)
    (hbnd : ∀ C ≥ 0, ∃ M ≥ 0, ∀ s ∈ Icc t₀ T,
      ∀ (y : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)),
        ‖y‖ + ‖u‖ ≤ C → |(Λ s y u).toReal| ≤ M)
    (hg_real : ∀ z, g z < ⊤)
    (hg_loc : ∀ z₀ : EuclideanSpace ℝ (Fin n), ∃ r > 0, ∃ M : ℝ, 0 ≤ M ∧
      ∀ z ∈ Metric.ball z₀ r, |(g z).toReal| ≤ M)
    (hg_lb : ∃ m_g : ℝ, ∀ z, (m_g : EReal) ≤ g z)
    (hU_or_S : (0 : EuclideanSpace ℝ (Fin m)) ∈ U ∨ S = univ)
    (hδ : δ ∈ Ico t₀ T) (hδ_star : 0 ≤ δ_star) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ Icc t₀ δ, ∀ x ∈ Metric.closedBall x_star δ_star,
      ∀ (y_star : ℝ → EuclideanSpace ℝ (Fin n)) (u_star : ℝ → EuclideanSpace ℝ (Fin m)),
        IsBolzaMin t T Λ b U S g x y_star u_star →
        erealSetIntegral (fun s ↦ Λ s (y_star s) (u_star s)) t T ≤ (B : EReal) := by
  rcases (basicAssumptions_iff ..).mp hb with
    ⟨ht₀T, hnb, hmeas, _, hθ, hb_lg, _, hU_cone, hg_bot, _, hlg, hex_adm⟩
  obtain ⟨m_g, hm_g⟩ := hg_lb
  set R_y : ℝ := (1 + (‖x_star‖ + δ_star)) * Real.exp (θ * (T - t₀))
  have hRy_nn : 0 ≤ R_y := by positivity
  obtain ⟨M_Λ, _, hM_Λ⟩ := hbnd (R_y + 1) (by linarith)
  obtain ⟨M_g, _, hM_g⟩ := bounded_on_closedBall_of_locallyBounded hg_loc R_y
  set C : ℝ := max 0 M_Λ * (T - t₀) + M_g
  refine ⟨max 0 (C - m_g), le_max_left 0 _, fun t ht x hx y_star u_star hmin ↦ ?_⟩
  have htT : t < T := lt_of_le_of_lt ht.2 hδ.2
  have hx_norm : ‖x‖ ≤ ‖x_star‖ + δ_star := by
    have h1 : dist x x_star ≤ δ_star := Metric.mem_closedBall.mp hx
    rw [dist_eq_norm] at h1
    calc ‖x‖ = ‖(x - x_star) + x_star‖ := by abel_nf
      _ ≤ ‖x - x_star‖ + ‖x_star‖ := norm_add_le _ _
      _ ≤ ‖x_star‖ + δ_star := by linarith
  have hx_le_Ry : ‖x‖ ≤ R_y := by
    have hexp : 1 ≤ Real.exp (θ * (T - t₀)) :=
      Real.one_le_exp (mul_nonneg hθ (sub_nonneg.mpr ht₀T.le))
    nlinarith
  have hxS : x ∈ S := by
    have hadm_star := ((isBolzaMin_iff ..).mp hmin).1
    have hyt : y_star t = x := ((isBolzaAdmissible_iff ..).mp hadm_star).2.2.2.1
    rw [← hyt]
    exact ((isBolzaAdmissible_iff ..).mp hadm_star).2.2.2.2.2.1 t ⟨le_rfl, htT.le⟩
  rcases hU_or_S with h0U | hSuniv
  · let y₀ : ℝ → EuclideanSpace ℝ (Fin n) := fun _ ↦ x
    let u₀ : ℝ → EuclideanSpace ℝ (Fin m) := fun _ ↦ 0
    have hy₀_w11 : MemW11 t T y₀ := by
      rw [memW11_iff]
      refine ⟨(LipschitzWith.const x).lipschitzOnWith.absolutelyContinuousOnInterval, ?_⟩
      simp only [y₀, deriv_const']
      exact MemLp.zero
    have hM : ∀ s ∈ Icc t T, |(Λ s (y₀ s) (u₀ s)).toReal| ≤ M_Λ := fun s hs ↦
      hM_Λ s (Icc_subset_Icc_left ht.1 hs) x 0 (by simp; linarith)
    have hfin_t : ∀ s ∈ Icc t T, Λ s (y₀ s) (u₀ s) < ⊤ := fun s hs ↦
      hfin s (Icc_subset_Icc_left ht.1 hs) x 0
    have hcost_pair := (erealSetIntegral_and_bolzaCost_bounded ht.1 htT.le hnb hmeas
      hy₀_w11.continuousOn measurable_const.aemeasurable hM hfin_t (hg_bot x) (hg_real x)).2
    have hg_x : (g x).toReal ≤ M_g := (abs_le.mp (hM_g x hx_le_Ry)).2
    have hcost_C : bolzaCost t T Λ g y₀ u₀ ≤ (C : EReal) :=
      hcost_pair.trans (EReal.coe_le_coe_iff.mpr (by dsimp [y₀, C]; linarith))
    have hadm₀ : IsBolzaAdmissible t T Λ b U S g x y₀ u₀ := by
      rw [isBolzaAdmissible_iff]
      refine ⟨hy₀_w11, measurable_const.aemeasurable,
        Eventually.of_forall fun _ ↦ by simp [y₀, u₀], rfl,
        Eventually.of_forall fun _ ↦ h0U, fun _ _ ↦ hxS,
        lt_of_le_of_lt hcost_C (EReal.coe_lt_top _)⟩
    exact integral_cost_le_of_isBolzaMin_competitor hmin hadm₀ hcost_C (hm_g (y_star T))
  · subst hSuniv
    obtain ⟨y₀, u₀, hadm₀, hu₀_norm, hy₀_gron⟩ :=
      exists_bounded_control_admissible_of_univ ht.1 htT hnb hmeas hθ hb_lg hU_cone hg_bot hlg
        hfin hbnd hg_real (hex_adm t ⟨ht.1, htT.le⟩ x (mem_univ x))
    have hy₀_ry : ∀ s ∈ Icc t T, ‖y₀ s‖ ≤ R_y := fun s hs ↦
      (hy₀_gron s hs).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
    have hM : ∀ s ∈ Icc t T, |(Λ s (y₀ s) (u₀ s)).toReal| ≤ M_Λ := fun s hs ↦
      hM_Λ s (Icc_subset_Icc_left ht.1 hs) (y₀ s) (u₀ s) (add_le_add (hy₀_ry s hs) (hu₀_norm s hs))
    have hfin_t : ∀ s ∈ Icc t T, Λ s (y₀ s) (u₀ s) < ⊤ := fun s hs ↦
      hfin s (Icc_subset_Icc_left ht.1 hs) (y₀ s) (u₀ s)
    have hcost_pair := (erealSetIntegral_and_bolzaCost_bounded ht.1 htT.le hnb hmeas
      ((isBolzaAdmissible_iff ..).mp hadm₀).1.continuousOn
      ((isBolzaAdmissible_iff ..).mp hadm₀).2.1
      hM hfin_t (hg_bot (y₀ T)) (hg_real (y₀ T))).2
    have hg_T : (g (y₀ T)).toReal ≤ M_g :=
      (abs_le.mp (hM_g (y₀ T) (hy₀_ry T ⟨htT.le, le_rfl⟩))).2
    have hcost_C : bolzaCost t T Λ g y₀ u₀ ≤ (C : EReal) :=
      hcost_pair.trans (EReal.coe_le_coe_iff.mpr (by dsimp [C]; linarith))
    exact integral_cost_le_of_isBolzaMin_competitor hmin hadm₀ hcost_C (hm_g (y_star T))

end UniformCostBounds

end Papers.arxiv_2201_06158

end
