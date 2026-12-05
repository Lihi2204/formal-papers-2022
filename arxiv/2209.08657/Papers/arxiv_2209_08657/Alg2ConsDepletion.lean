module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Owen Shen, "Online Regenerative Learning", arXiv:2209.08657 (v1), https://arxiv.org/abs/2209.08657.
Original paper copyright (c) 2022 Owen Shen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2209_08657.Alg2Policy
public import Papers.arxiv_2209_08657.DiscreteRegenerative
public import Papers.arxiv_2209_08657.DualConcentration
public import Papers.arxiv_2209_08657.RegretDefinitions
public import Papers.arxiv_2209_08657.StageLagrangian

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Independence.InfinitePi

/-!
# Post-Cycle Consumption Deviations and Pathwise Depletion Bounds for Algorithm 2

Second part of the Algorithm 2 formalization for Owen Shen, *Online Regenerative Learning*
(`arXiv:2209.08657v1`), under standard Lean axioms:

- Post-cycle conditional expectation and stage-Lagrangian gap bounds via `P.postCycle_indep`
  (`alg2Epoch_consDiff_postCycle_bound`, `alg2Epoch_lagrangian_postCycle_bound`).
- Coordinatewise consumption deviations `alg2CoordCons`, maximal `L¹` empirical-process bounds
  `alg2CoordMaxDev`, `integral_alg2CoordMaxDev_le`, and pathwise remaining-time / binding-leftover
  inequalities (`alg2Pathwise_remTime_le`, `alg2Pathwise_bindingLeftover_le`).
- Pathwise regret decomposition `alg2Literal_pathwise_decomp` for the literal warmup-zero rule
  `alg2LiteralAction`.

## Main declarations
- Consumption & post-cycle bounds: `alg2CoordCons`, `alg2Epoch_consDiff_postCycle_bound`,
  `alg2Epoch_lagrangian_postCycle_bound`.
- Maximal deviation & pathwise bounds: `alg2CoordMaxDev`, `integral_alg2CoordMaxDev_le`,
  `alg2Pathwise_remTime_le`, `alg2Pathwise_bindingLeftover_le`, `alg2Literal_pathwise_decomp`.

## Source correspondence
- `main.tex` (`arXiv:2209.08657v1`):
  - Proof of Theorem `\ref{7.2}` (L1598–1710): consumption, depletion, and leftover control
    without the martingale/Doob circularity.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_08657

open Finset Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Post-Cycle Consumption Deviations and Pathwise Depletion Bounds -/

section PostCycleConsAndPathwiseDepletion

private lemma measurable_nat_index_a2 {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {F : ℕ → Ω → β} (hF : ∀ k, Measurable (F k)) {κ : Ω → ℕ} (hκ : Measurable κ) :
    Measurable (fun ω ↦ F (κ ω) ω) := fun s hs ↦ by
  rw [show (fun ω ↦ F (κ ω) ω) ⁻¹' s = ⋃ k : ℕ, (κ ⁻¹' {k}) ∩ (F k ⁻¹' s) by ext ω; simp]
  exact MeasurableSet.iUnion fun k ↦ (hκ (measurableSet_singleton k)).inter (hF k hs)

private def seqArrivalA2 {α : Type*} (v : ℕ → ℕ × (ℕ → α)) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, (v j).1

private def seqRenewalCountA2 {α : Type*} (v : ℕ → ℕ × (ℕ → α)) (Δ : ℕ) : ℕ :=
  ∑ k ∈ Finset.range Δ, if seqArrivalA2 v (k + 1) ≤ Δ then 1 else 0

private def seqValueA2 {α : Type*} (v : ℕ → ℕ × (ℕ → α)) (Δ : ℕ) : α :=
  (v (seqRenewalCountA2 v Δ)).2 (Δ - seqArrivalA2 v (seqRenewalCountA2 v Δ))

private lemma seqArrivalA2_succ {α : Type*} (v : ℕ → ℕ × (ℕ → α)) (k : ℕ) :
    seqArrivalA2 v (k + 1) = seqArrivalA2 v k + (v k).1 := by
  simp [seqArrivalA2, Finset.sum_range_succ]

private lemma id_le_seqArrivalA2 {α : Type*} {v : ℕ → ℕ × (ℕ → α)} (hv : ∀ j, 1 ≤ (v j).1)
    (k : ℕ) : k ≤ seqArrivalA2 v k := by
  induction k with
  | zero => simp [seqArrivalA2]
  | succ m ih => rw [seqArrivalA2_succ]; have := hv m; omega

private lemma seqArrivalA2_seqRenewalCountA2_bounds {α : Type*} {v : ℕ → ℕ × (ℕ → α)}
    (hv : ∀ j, 1 ≤ (v j).1) (Δ : ℕ) :
    seqArrivalA2 v (seqRenewalCountA2 v Δ) ≤ Δ ∧
      Δ < seqArrivalA2 v (seqRenewalCountA2 v Δ + 1) := by
  classical
  have hsm : StrictMono (seqArrivalA2 v) := strictMono_nat_of_lt_succ fun k ↦ by
    rw [seqArrivalA2_succ]; exact Nat.lt_add_of_pos_right (hv k)
  have hex : ∃ k, ¬ seqArrivalA2 v (k + 1) ≤ Δ :=
    ⟨Δ, by have := id_le_seqArrivalA2 hv (Δ + 1); omega⟩
  let m := Nat.find hex
  have hm_not : Δ < seqArrivalA2 v (m + 1) := Nat.lt_of_not_ge (Nat.find_spec hex)
  have hm_le : m ≤ Δ := Nat.find_min' hex (by have := id_le_seqArrivalA2 hv (Δ + 1); omega)
  have hS : (Finset.range Δ).filter (fun k ↦ seqArrivalA2 v (k + 1) ≤ Δ) = Finset.range m := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨_, hk⟩ ↦ Nat.lt_of_not_le fun hmk ↦ absurd
      ((hsm.monotone (Nat.succ_le_succ hmk)).trans hk) (not_le.mpr hm_not),
      fun hk ↦ ⟨hk.trans_le hm_le, not_not.mp (Nat.find_min hex hk)⟩⟩
  rw [show seqRenewalCountA2 v Δ = m by
    rw [seqRenewalCountA2, ← Finset.card_filter, hS, Finset.card_range]]
  refine ⟨?_, hm_not⟩
  rcases Nat.eq_zero_or_pos m with hm | hm
  · rw [hm]; simp [seqArrivalA2]
  · have hle : seqArrivalA2 v (m - 1 + 1) ≤ Δ :=
      not_not.mp (Nat.find_min hex (Nat.sub_lt hm one_pos))
    rwa [Nat.sub_add_cancel hm] at hle

private lemma measurable_seqValueA2 {α : Type*} [MeasurableSpace α] (Δ : ℕ) :
    Measurable (fun v : ℕ → ℕ × (ℕ → α) ↦ seqValueA2 v Δ) := by
  have harr (k : ℕ) : Measurable (fun v : ℕ → ℕ × (ℕ → α) ↦ seqArrivalA2 v k) :=
    Finset.measurable_sum _ fun j _ ↦ measurable_fst.comp (measurable_pi_apply j)
  exact measurable_nat_index_a2 (fun k ↦ measurable_nat_index_a2
    (fun s ↦ (measurable_pi_apply s).comp (measurable_snd.comp (measurable_pi_apply k)))
    (measurable_const.sub (harr k))) (Finset.measurable_sum _ fun k _ ↦ Measurable.ite
      (measurableSet_le (harr (k + 1)) measurable_const) measurable_const measurable_const)

private lemma seqValueA2_orig_eq {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace α] {T : ℕ} (P : DiscreteRegenerativeProcess Ω μ α T) (Δ : ℕ) (ω : Ω) :
    seqValueA2 (fun j ↦ (P.cycleLen j ω, P.cycleVal j ω)) Δ = P.value Δ ω := by
  have harr (k : ℕ) : seqArrivalA2 (fun j ↦ (P.cycleLen j ω, P.cycleVal j ω)) k =
      P.arrivalTime k ω := by rw [seqArrivalA2, P.arrivalTime_def]
  have hrc : seqRenewalCountA2 (fun j ↦ (P.cycleLen j ω, P.cycleVal j ω)) Δ =
      P.renewalCount Δ ω := by simp only [seqRenewalCountA2, P.renewalCount_def, harr]
  rw [seqValueA2, P.value_def, hrc, harr]

private lemma seqValueA2_postCycle_eq {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace α] {T : ℕ} (P : DiscreteRegenerativeProcess Ω μ α T)
    (u₀ t : ℕ) (ω : Ω) (ht : P.arrivalTime (P.renewalCount u₀ ω + 1) ω ≤ t) :
    let K := P.renewalCount u₀ ω + 1
    let V := fun j ↦ (P.cycleLen (K + j) ω, P.cycleVal (K + j) ω)
    P.value t ω = seqValueA2 V (t - P.arrivalTime K ω) := by
  intro K V; change P.arrivalTime K ω ≤ t at ht
  have harr (k : ℕ) : P.arrivalTime (K + k) ω = P.arrivalTime K ω + seqArrivalA2 V k := by
    induction k with
    | zero => simp [seqArrivalA2]
    | succ k ih =>
      rw [← Nat.add_assoc, P.arrivalTime_succ, ih, seqArrivalA2_succ]; dsimp [V]; omega
  have hbd := seqArrivalA2_seqRenewalCountA2_bounds
    (fun j ↦ show 1 ≤ (V j).1 from P.cycleLen_pos (K + j) ω) (t - P.arrivalTime K ω)
  set r := seqRenewalCountA2 V (t - P.arrivalTime K ω)
  have hrc : P.renewalCount t ω = K + r := P.renewalCount_eq_iff.mpr
    ⟨by rw [harr r]; have := hbd.1; omega,
      by rw [Nat.add_assoc, harr (r + 1)]; have := hbd.2; omega⟩
  rw [P.value_def, hrc, harr r, seqValueA2]; dsimp only [V]; rw [Nat.sub_add_eq]

private lemma norm_mem_omegaP_le_a2 {m : ℕ} {d_under rbar : ℝ} {p : EuclideanSpace ℝ (Fin m)}
    (hp : p ∈ omegaP d_under rbar) : ‖p‖ ≤ rbar / d_under := by
  obtain ⟨hnn, hsum⟩ := mem_omegaP_iff.mp hp
  refine (le_of_sq_le_sq ?_ (Finset.sum_nonneg fun i _ ↦ hnn i)).trans hsum
  rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hnn i

/-- Diameter bound `‖p - p*‖ ≤ 2 * (rbar / d_under)` for points in `omegaP d_under rbar`. -/
theorem norm_sub_le_two_div_omegaP {m : ℕ} {d_under rbar : ℝ}
    {p pStar : EuclideanSpace ℝ (Fin m)} (hp : p ∈ omegaP d_under rbar)
    (hpStar : pStar ∈ omegaP d_under rbar) : ‖p - pStar‖ ≤ 2 * (rbar / d_under) :=
  (norm_sub_le _ _).trans ((add_le_add (norm_mem_omegaP_le_a2 hp)
    (norm_mem_omegaP_le_a2 hpStar)).trans_eq (by ring))

private lemma measureReal_Ioc_le_abs_Ioi_a2 {ν : Measure ℝ} [IsProbabilityMeasure ν] (u v : ℝ) :
    ν.real (Set.Ioc u v) ≤ |(ν (Set.Ioi u)).toReal - (ν (Set.Ioi v)).toReal| := by
  rcases le_or_gt v u with hvu | huv
  · rw [Set.Ioc_eq_empty (not_lt.mpr hvu), measureReal_empty]; exact abs_nonneg _
  · have hunion : Set.Ioi u = Set.Ioc u v ∪ Set.Ioi v := by
      ext r; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun h ↦ (le_or_gt r v).imp (fun hr ↦ ⟨h, hr⟩) id, fun h ↦ h.elim And.left huv.trans⟩
    have hadd : ν.real (Set.Ioi u) = ν.real (Set.Ioc u v) + ν.real (Set.Ioi v) := by
      rw [hunion]
      exact measureReal_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2)
        measurableSet_Ioi
    simp only [Measure.real] at hadd ⊢
    exact (by linarith : (ν (Set.Ioc u v)).toReal =
      (ν (Set.Ioi u)).toReal - (ν (Set.Ioi v)).toReal) ▸ le_abs_self _

/-- Coordinate-`i` resource consumption `a_i * 1(r > ⟪a, q⟫)` at price vector `q`. -/
def alg2CoordCons {m : ℕ} (q : EuclideanSpace ℝ (Fin m)) (i : Fin m)
    (z : EuclideanSpace ℝ (Fin m) × ℝ) : ℝ :=
  z.1 i * (if ⟪z.1, q⟫_ℝ < z.2 then (1 : ℝ) else 0)

theorem alg2CoordCons_def {m : ℕ} (q : EuclideanSpace ℝ (Fin m)) (i : Fin m)
    (z : EuclideanSpace ℝ (Fin m) × ℝ) :
    alg2CoordCons q i z = z.1 i * (if ⟪z.1, q⟫_ℝ < z.2 then (1 : ℝ) else 0) := by rfl

private lemma measurable_alg2CoordCons_unc {m : ℕ} (i : Fin m) :
    Measurable (fun w : (EuclideanSpace ℝ (Fin m) × ℝ) × EuclideanSpace ℝ (Fin m) ↦
      alg2CoordCons w.2 i w.1) :=
  ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).measurable.comp
    (measurable_fst.comp measurable_fst)).mul (Measurable.ite (measurableSet_lt
      (continuous_inner.measurable.comp ((measurable_fst.comp measurable_fst).prodMk
        measurable_snd)) (measurable_snd.comp measurable_fst)) measurable_const measurable_const)

theorem measurable_alg2CoordCons {m : ℕ} (q : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    Measurable (alg2CoordCons q i) :=
  (measurable_alg2CoordCons_unc i).comp (measurable_id.prodMk measurable_const)

private lemma abs_alg2CoordCons_le {m : ℕ} (q : EuclideanSpace ℝ (Fin m)) (i : Fin m)
    {z : EuclideanSpace ℝ (Fin m) × ℝ} {abar : ℝ} (hz : ‖z.1‖ ≤ abar) :
    |alg2CoordCons q i z| ≤ abar := by
  have hi : |z.1 i| ≤ abar := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le z.1 i).trans hz
  rw [alg2CoordCons, abs_mul]; split_ifs <;> simp [hi, (norm_nonneg z.1).trans hz]

theorem abs_alg2CoordCons_sub_le {m : ℕ} (q pStar : EuclideanSpace ℝ (Fin m)) (i : Fin m)
    {z : EuclideanSpace ℝ (Fin m) × ℝ} {abar : ℝ} (hz : ‖z.1‖ ≤ abar) :
    |alg2CoordCons q i z - alg2CoordCons pStar i z| ≤ abar := by
  have hi : |z.1 i| ≤ abar := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le z.1 i).trans hz
  rw [alg2CoordCons, alg2CoordCons, ← mul_sub, abs_mul]
  exact (mul_le_mul hi (by split_ifs <;> norm_num) (abs_nonneg _)
    ((norm_nonneg z.1).trans hz)).trans_eq (mul_one _)

private lemma consDiff_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m T : ℕ}
    {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
    {d pStar : EuclideanSpace ℝ (Fin m)} {d_under d_bar rbar abar lamMin lamDens muDens : ℝ}
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    (s : ℕ) (i : Fin m) {q : EuclideanSpace ℝ (Fin m)} (hq : q ∈ omegaP d_under rbar) :
    ∫ ω, |alg2CoordCons q i (P.value s ω) - alg2CoordCons pStar i (P.value s ω)| ∂μ ≤
      muDens * abar ^ 2 * ‖q - pStar‖ := by
  let f (x : EuclideanSpace ℝ (Fin m)) (y : ℝ) : ℝ :=
    |alg2CoordCons q i (x, y) - alg2CoordCons pStar i (x, y)|
  have hf_meas : Measurable (Function.uncurry f) := continuous_abs.measurable.comp
    ((measurable_alg2CoordCons q i).sub (measurable_alg2CoordCons pStar i))
  have ha_m : Measurable fun ω ↦ (P.value s ω).1 := measurable_fst.comp (P.measurable_value s)
  have hr_m : Measurable fun ω ↦ (P.value s ω).2 := measurable_snd.comp (P.measurable_value s)
  have ha_bdd : ∀ᵐ ω ∂μ, ‖(P.value s ω).1‖ ≤ abar := (hOLP.value_ae_bounded s).mono fun _ h ↦ h.1
  have hf_int_μ : Integrable (fun ω ↦ f (P.value s ω).1 (P.value s ω).2) μ :=
    Integrable.of_bound (hf_meas.comp (ha_m.prodMk hr_m)).aestronglyMeasurable abar
      (ha_bdd.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact abs_alg2CoordCons_sub_le q pStar i hω)
  have hcomp_eq : ∫ ω, f (P.value s ω).1 (P.value s ω).2 ∂μ =
      ∫ x, ∫ y, f x y ∂(condDistrib (fun ω ↦ (P.value s ω).2) (fun ω ↦ (P.value s ω).1) μ x)
        ∂(μ.map fun ω ↦ (P.value s ω).1) := by
    change ∫ ω, Function.uncurry f ((P.value s ω).1, (P.value s ω).2) ∂μ = _
    rw [← integral_map (ha_m.aemeasurable.prodMk hr_m.aemeasurable) hf_meas.aestronglyMeasurable,
      ← compProd_map_condDistrib ha_m.aemeasurable hr_m.aemeasurable, Measure.integral_compProd (by
        rwa [compProd_map_condDistrib ha_m.aemeasurable hr_m.aemeasurable,
          integrable_map_measure hf_meas.aestronglyMeasurable
            (ha_m.aemeasurable.prodMk hr_m.aemeasurable)])]
    simp_rw [Function.uncurry_apply_pair]
  have hcond_int := ((integrable_map_measure hf_meas.aestronglyMeasurable
    (ha_m.aemeasurable.prodMk hr_m.aemeasurable)).mpr hf_int_μ).integral_condDistrib_map
    ha_m.aemeasurable hr_m.aemeasurable
  have hx_bdd : ∀ᵐ x ∂(μ.map fun ω ↦ (P.value s ω).1), ‖x‖ ≤ abar :=
    (ae_map_iff ha_m.aemeasurable (isClosed_le continuous_norm continuous_const).measurableSet).mpr
      ha_bdd
  have hpt_x : ∀ᵐ x ∂(μ.map fun ω ↦ (P.value s ω).1),
      ∫ y, f x y ∂(condDistrib (fun ω ↦ (P.value s ω).2) (fun ω ↦ (P.value s ω).1) μ x) ≤
        muDens * abar ^ 2 * ‖q - pStar‖ := by
    filter_upwards [hx_bdd, hOLP.value_condDistrib_lipschitz s q hq] with x hx hdx
    let ν := condDistrib (fun ω ↦ (P.value s ω).2) (fun ω ↦ (P.value s ω).1) μ x
    let u := ⟪x, q⟫_ℝ; let uStar := ⟪x, pStar⟫_ℝ; let lo := min u uStar; let hi := max u uStar
    have hfx_int : Integrable (f x) ν := Integrable.of_bound
      (hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable abar
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        exact abs_alg2CoordCons_sub_le q pStar i (z := (x, y)) hx)
    have hpt_y (y : ℝ) : f x y ≤ (Set.Ioc lo hi).indicator (fun _ ↦ |x i|) y := by
      rw [show f x y = |x i| * |(if u < y then (1 : ℝ) else 0) - (if uStar < y then 1 else 0)| by
        dsimp only [f, alg2CoordCons, u, uStar]; rw [← mul_sub, abs_mul]]
      by_cases hy : y ∈ Set.Ioc lo hi
      · rw [Set.indicator_of_mem hy]
        exact mul_le_of_le_one_right (abs_nonneg _) (by split_ifs <;> norm_num)
      · rw [Set.indicator_of_notMem hy]
        rcases le_or_gt y lo with hle | hgt
        · simp [not_lt.mpr (hle.trans (min_le_left _ _)), not_lt.mpr (hle.trans (min_le_right _ _))]
        · have hhi : hi < y := by by_contra hle; exact hy ⟨hgt, not_lt.mp hle⟩
          simp [lt_of_le_of_lt (le_max_left _ _) hhi, lt_of_le_of_lt (le_max_right _ _) hhi]
    have hxi_le : |x i| ≤ abar := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans hx
    have hinner_bd : |⟪x, q - pStar⟫_ℝ| ≤ abar * ‖q - pStar‖ :=
      (abs_real_inner_le_norm x _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    have hIoc_le : ν.real (Set.Ioc lo hi) ≤ muDens * (abar * ‖q - pStar‖) := by
      refine (measureReal_Ioc_le_abs_Ioi_a2 lo hi).trans (le_trans (le_of_eq ?_)
        (hdx.trans (mul_le_mul_of_nonneg_left hinner_bd hOLP.hmuDens_pos.le)))
      rcases le_total u uStar with hu | hu
      · dsimp only [lo, hi]; rw [min_eq_left hu, max_eq_right hu]
      · dsimp only [lo, hi]; rw [min_eq_right hu, max_eq_left hu, abs_sub_comm]
    calc ∫ y, f x y ∂ν
        ≤ ∫ y, (Set.Ioc lo hi).indicator (fun _ ↦ |x i|) y ∂ν :=
          integral_mono hfx_int ((integrable_const _).indicator measurableSet_Ioc) hpt_y
      _ = ν.real (Set.Ioc lo hi) * |x i| := by
          rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul]
      _ ≤ (muDens * (abar * ‖q - pStar‖)) * abar := mul_le_mul hIoc_le hxi_le (abs_nonneg _)
          (mul_nonneg hOLP.hmuDens_pos.le (mul_nonneg hOLP.habar_pos.le (norm_nonneg _)))
      _ = muDens * abar ^ 2 * ‖q - pStar‖ := by ring
  rw [hcomp_eq]; exact (integral_mono_ae hcond_int (integrable_const _) hpt_x).trans_eq (by simp)

private lemma postCycle_expectation_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m T n : ℕ}
    {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
    {d pStar : EuclideanSpace ℝ (Fin m)} {d_under d_bar rbar abar lamMin lamDens muDens : ℝ}
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    (f : (EuclideanSpace ℝ (Fin m) × ℝ) → EuclideanSpace ℝ (Fin m) → ℝ)
    (hf_meas : Measurable (Function.uncurry f)) (hf_nn : ∀ z q, 0 ≤ f z q) {B_f : ℝ}
    (hf_bdd : ∀ {z q}, ‖z.1‖ ≤ abar → q ∈ omegaP d_under rbar → f z q ≤ B_f)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) (hg_meas : Measurable g) {B_g : ℝ}
    (hg_nn : ∀ {q}, q ∈ omegaP d_under rbar → 0 ≤ g q)
    (hg_bdd : ∀ {q}, q ∈ omegaP d_under rbar → g q ≤ B_g)
    (h_uncond : ∀ s < n, ∀ q ∈ omegaP d_under rbar, ∫ ω, f (P.value s ω) q ∂μ ≤ g q)
    {u₀ : ℕ} (epochPrice : (Fin u₀ → EuclideanSpace ℝ (Fin m) × ℝ) → EuclideanSpace ℝ (Fin m))
    (hMeas : Measurable epochPrice) (hMem : ∀ h, epochPrice h ∈ omegaP d_under rbar)
    (t : Fin n) (ht_ge : u₀ + T ≤ t.1) (p_t : Ω → EuclideanSpace ℝ (Fin m))
    (hMatch : ∀ᵐ ω ∂μ, p_t ω = epochPrice (fun j : Fin u₀ ↦ P.value j.1 ω)) :
    ∫ ω, f (P.value t.1 ω) (p_t ω) ∂μ ≤ ∫ ω, g (p_t ω) ∂μ := by
  let K_k (ω : Ω) := P.renewalCount u₀ ω + 1
  let U (ω : Ω) := (fun j : Fin u₀ ↦ P.value j.1 ω, P.arrivalTime (K_k ω) ω)
  let C (ω : Ω) (j : ℕ) := (P.cycleLen j ω, P.cycleVal j ω)
  let V (ω : Ω) (j : ℕ) := C ω (K_k ω + j)
  have hK_m : Measurable K_k := (P.measurable_renewalCount u₀).add_const 1
  have hU_m : Measurable U := (measurable_pi_iff.mpr fun j : Fin u₀ ↦ P.measurable_value j.1).prodMk
    (measurable_nat_index_a2 P.measurable_arrivalTime hK_m)
  have hC_m (j : ℕ) : Measurable (fun ω ↦ C ω j) :=
    (P.measurable_cycleLen j).prodMk (P.measurable_cycleVal j)
  have hC_all : Measurable C := measurable_pi_iff.mpr hC_m
  have hV_m : Measurable V :=
    measurable_pi_iff.mpr fun j ↦ measurable_nat_index_a2 hC_m (hK_m.add_const j)
  have hpost := P.postCycle_indep u₀
  have hV_law : μ.map V = μ.map C := by
    have hVk_m (j : ℕ) : Measurable (fun ω ↦ C ω (K_k ω + j)) :=
      measurable_nat_index_a2 hC_m (hK_m.add_const j)
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hVk_m).mp hpost.2.1,
      (iIndepFun_iff_map_fun_eq_infinitePi_map hC_m).mp P.iIndepFun_cycle]
    exact congrArg Measure.infinitePi (funext fun j ↦
      (hpost.2.2 j).map_eq.trans (P.identDistrib_cycle j).map_eq.symm)
  let H : ((Fin u₀ → EuclideanSpace ℝ (Fin m) × ℝ) × ℕ) ×
      (ℕ → ℕ × (ℕ → EuclideanSpace ℝ (Fin m) × ℝ)) → ℝ := fun z ↦
    f (seqValueA2 z.2 (t.1 - z.1.2)) (epochPrice z.1.1)
  have hseq_m : Measurable (fun z : ((Fin u₀ → EuclideanSpace ℝ (Fin m) × ℝ) × ℕ) ×
      (ℕ → ℕ × (ℕ → EuclideanSpace ℝ (Fin m) × ℝ)) ↦ seqValueA2 z.2 (t.1 - z.1.2)) :=
    measurable_nat_index_a2 (fun Δ ↦ (measurable_seqValueA2 Δ).comp measurable_snd)
      (measurable_const.sub (measurable_snd.comp measurable_fst))
  have hH_m : Measurable H :=
    hf_meas.comp (hseq_m.prodMk (hMeas.comp (measurable_fst.comp measurable_fst)))
  have hT_le (ω : Ω) : P.arrivalTime (K_k ω) ω ≤ t.1 :=
    (P.lt_arrivalTime_renewalCount_succ_le u₀ ω).2.trans ht_ge
  have hU_supp : ∀ᵐ x ∂(μ.map U), x.2 ≤ t.1 :=
    (ae_map_iff hU_m.aemeasurable (measurableSet_le measurable_snd measurable_const)).mpr
      (Eventually.of_forall hT_le)
  have hV_supp : ∀ᵐ v ∂(μ.map V), ∀ Δ : Fin n, ‖(seqValueA2 v Δ.1).1‖ ≤ abar := by
    rw [hV_law]; refine ae_all_iff.mpr fun Δ : Fin n ↦ (ae_map_iff hC_all.aemeasurable
      (measurableSet_le (continuous_norm.measurable.comp
        (measurable_fst.comp (measurable_seqValueA2 Δ.1))) measurable_const)).mpr
      (((hOLP.value_ae_bounded Δ.1).mono fun _ h ↦ h.1).mono fun ω hω ↦ by
        dsimp only [C, Function.comp_apply]; rw [seqValueA2_orig_eq P Δ.1 ω]; exact hω)
  have hprod_int : Integrable H ((μ.map U).prod (μ.map V)) :=
    Integrable.of_bound hH_m.aestronglyMeasurable B_f
      (((Measure.quasiMeasurePreserving_fst.ae hU_supp).and
        (Measure.quasiMeasurePreserving_snd.ae hV_supp)).mono fun z ⟨_, hz2⟩ ↦ by
          have hΔ : t.1 - z.1.2 < n := by omega
          rw [Real.norm_of_nonneg (hf_nn _ _)]; exact hf_bdd (hz2 ⟨t.1 - z.1.2, hΔ⟩) (hMem _))
  have h_inner_le : ∀ᵐ x ∂(μ.map U), ∫ v, H (x, v) ∂(μ.map V) ≤ g (epochPrice x.1) := by
    filter_upwards [hU_supp] with x hx
    have h_eq_orig : ∫ v, H (x, v) ∂(μ.map V) =
        ∫ ω, f (P.value (t.1 - x.2) ω) (epochPrice x.1) ∂μ := by
      rw [hV_law, integral_map hC_all.aemeasurable (show Measurable (fun v ↦ H (x, v)) from
        hH_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
        dsimp only [H]; rw [seqValueA2_orig_eq])
    rw [h_eq_orig]; exact h_uncond (t.1 - x.2) (by omega) (epochPrice x.1) (hMem x.1)
  have hgU : AEStronglyMeasurable
      (fun x : (Fin u₀ → EuclideanSpace ℝ (Fin m) × ℝ) × ℕ ↦ g (epochPrice x.1)) (μ.map U) :=
    (hg_meas.comp (hMeas.comp measurable_fst)).aestronglyMeasurable
  have h_g_int : Integrable (fun x : (Fin u₀ → EuclideanSpace ℝ (Fin m) × ℝ) × ℕ ↦
      g (epochPrice x.1)) (μ.map U) :=
    Integrable.of_bound hgU B_g (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (hg_nn (hMem _))]; exact hg_bdd (hMem _))
  have h_back : ∫ x, g (epochPrice x.1) ∂(μ.map U) = ∫ ω, g (p_t ω) ∂μ := by
    rw [integral_map hU_m.aemeasurable hgU]
    exact integral_congr_ae (hMatch.mono fun ω hmt ↦ by dsimp only [U]; rw [← hmt])
  calc ∫ ω, f (P.value t.1 ω) (p_t ω) ∂μ
      = ∫ ω, H (U ω, V ω) ∂μ := integral_congr_ae (hMatch.mono fun ω hmt ↦ by
          dsimp only [H, U, V]; rw [hmt, ← seqValueA2_postCycle_eq P u₀ t.1 ω (hT_le ω)])
    _ = ∫ x, (∫ v, H (x, v) ∂(μ.map V)) ∂(μ.map U) := by
        rw [← integral_map (hU_m.prodMk hV_m).aemeasurable hH_m.aestronglyMeasurable,
          (indepFun_iff_map_prod_eq_prod_map_map hU_m.aemeasurable hV_m.aemeasurable).mp hpost.1,
          integral_prod _ hprod_int]
    _ ≤ ∫ x, g (epochPrice x.1) ∂(μ.map U) :=
        integral_mono_ae hprod_int.integral_prod_left h_g_int h_inner_le
    _ = ∫ ω, g (p_t ω) ∂μ := h_back

/-- Post-cycle expected consumption deviation for an epoch-measurable price `p_t`. -/
theorem alg2Epoch_consDiff_postCycle_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m T n : ℕ}
    {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
    {d pStar : EuclideanSpace ℝ (Fin m)} {d_under d_bar rbar abar lamMin lamDens muDens : ℝ}
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    {u₀ : ℕ} (epochPrice : (Fin u₀ → EuclideanSpace ℝ (Fin m) × ℝ) → EuclideanSpace ℝ (Fin m))
    (hMeas : Measurable epochPrice) (hMem : ∀ h, epochPrice h ∈ omegaP d_under rbar)
    (t : Fin n) (ht_ge : u₀ + T ≤ t.1) (i : Fin m) (p_t : Ω → EuclideanSpace ℝ (Fin m))
    (hMatch : ∀ᵐ ω ∂μ, p_t ω = epochPrice (fun j : Fin u₀ ↦ P.value j.1 ω)) :
    ∫ ω, |alg2CoordCons (p_t ω) i (P.value t.1 ω) -
        alg2CoordCons pStar i (P.value t.1 ω)| ∂μ ≤
      (muDens * abar ^ 2) * ∫ ω, ‖p_t ω - pStar‖ ∂μ := by
  simpa only [integral_const_mul] using postCycle_expectation_le hOLP
    (fun z q ↦ |alg2CoordCons q i z - alg2CoordCons pStar i z|)
    (continuous_abs.measurable.comp ((measurable_alg2CoordCons_unc i).sub
      ((measurable_alg2CoordCons pStar i).comp measurable_fst)))
    (fun _ _ ↦ abs_nonneg _) (fun hz _ ↦ abs_alg2CoordCons_sub_le _ _ i hz)
    (fun q ↦ muDens * abar ^ 2 * ‖q - pStar‖)
    (measurable_const.mul (continuous_norm.measurable.comp (measurable_id.sub_const pStar)))
    (fun _ ↦ mul_nonneg (mul_nonneg hOLP.hmuDens_pos.le (sq_nonneg _)) (norm_nonneg _))
    (fun hq ↦ mul_le_mul_of_nonneg_left (norm_sub_le_two_div_omegaP hq hOLP.pStar_mem_omegaP)
      (mul_nonneg hOLP.hmuDens_pos.le (sq_nonneg _)))
    (fun s _ q hq ↦ consDiff_integral_le hOLP s i hq) epochPrice hMeas hMem t ht_ge p_t hMatch

/-- Post-cycle expected stage-Lagrangian gap for an epoch-measurable price `p_t`. -/
theorem alg2Epoch_lagrangian_postCycle_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m T n : ℕ}
    {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
    {d pStar : EuclideanSpace ℝ (Fin m)} {d_under d_bar rbar abar lamMin lamDens muDens : ℝ}
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    {u₀ : ℕ} (epochPrice : (Fin u₀ → EuclideanSpace ℝ (Fin m) × ℝ) → EuclideanSpace ℝ (Fin m))
    (hMeas : Measurable epochPrice) (hMem : ∀ h, epochPrice h ∈ omegaP d_under rbar)
    (t : Fin n) (ht_ge : u₀ + T ≤ t.1) (p_t : Ω → EuclideanSpace ℝ (Fin m))
    (hMatch : ∀ᵐ ω ∂μ, p_t ω = epochPrice (fun j : Fin u₀ ↦ P.value j.1 ω)) :
    ∫ ω, (stageLagrangian d pStar (P.value t.1 ω).1 (P.value t.1 ω).2 pStar -
      stageLagrangian d pStar (P.value t.1 ω).1 (P.value t.1 ω).2 (p_t ω)) ∂μ ≤
      (muDens * abar ^ 2) * ∫ ω, ‖p_t ω - pStar‖ ^ 2 ∂μ := by
  simpa only [integral_const_mul] using postCycle_expectation_le hOLP
    (fun z q ↦ stageLagrangian d pStar z.1 z.2 pStar - stageLagrangian d pStar z.1 z.2 q)
    (((measurable_stageLagrangian d pStar pStar).comp measurable_fst).sub
      (measurable_stageLagrangian_unc d pStar))
    (fun z q ↦ stageLagrangian_self_sub_nonneg d pStar z.1 z.2 q)
    (fun hz hq ↦ (stageLagrangian_self_sub_le_abs_inner _ _ _ _ _).trans
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul hz
        (norm_sub_le_two_div_omegaP hq hOLP.pStar_mem_omegaP) (norm_nonneg _) hOLP.habar_pos.le)))
    (fun q ↦ muDens * abar ^ 2 * ‖q - pStar‖ ^ 2)
    (measurable_const.mul
      ((continuous_norm.measurable.comp (measurable_id.sub_const pStar)).pow_const 2))
    (fun _ ↦ mul_nonneg (mul_nonneg hOLP.hmuDens_pos.le (sq_nonneg _)) (sq_nonneg _))
    (fun hq ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le_two_div_omegaP hq hOLP.pStar_mem_omegaP) 2)
      (mul_nonneg hOLP.hmuDens_pos.le (sq_nonneg _)))
    (fun s _ q hq ↦ by
      rw [norm_sub_rev q pStar]
      exact prop_R1_quad_upper d q pStar (measurable_fst.comp (P.measurable_value s)).aemeasurable
        (measurable_snd.comp (P.measurable_value s)).aemeasurable hOLP.hmuDens_pos.le
        ((hOLP.value_ae_bounded s).mono fun _ h ↦ h.1) (hOLP.value_condDistrib_lipschitz s q hq))
    epochPrice hMeas hMem t ht_ge p_t hMatch

private lemma cycleMean_alg2CoordCons_prop {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m T : ℕ}
    {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
    {d pStar : EuclideanSpace ℝ (Fin m)} {d_under d_bar rbar abar lamMin lamDens muDens : ℝ}
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens) (i : Fin m) :
    P.cycleMean (alg2CoordCons pStar i) ≤ d i ∧
      (0 < pStar i → P.cycleMean (alg2CoordCons pStar i) = d i) ∧
      |P.cycleMean (alg2CoordCons pStar i)| ≤ abar := by
  have hτ_int : Integrable (fun ω ↦ (P.cycleLen 0 ω : ℝ)) μ :=
    integrable_tau_of_le T (P.measurable_cycleLen 0) (ae_of_all μ (P.cycleLen_le 0))
  have hτ_pos := hOLP.cycleLen0_integral_pos
  have hcs_bdd : ∀ᵐ ω ∂μ,
      |P.cycleSum (alg2CoordCons pStar i) 0 ω| ≤ abar * (P.cycleLen 0 ω : ℝ) :=
    hOLP.ha_bdd.mono fun ω hω ↦ by
      rw [P.cycleSum_def]
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun s hs ↦
        abs_alg2CoordCons_le pStar i (hω s (Finset.mem_range.mp hs))).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]))
  have hcs_int : Integrable (P.cycleSum (alg2CoordCons pStar i) 0) μ := Integrable.of_bound
    (P.measurable_cycleSum (measurable_alg2CoordCons pStar i) 0).aestronglyMeasurable (abar * T)
    (hcs_bdd.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs]; exact hω.trans (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (P.cycleLen_le 0 ω)) hOLP.habar_pos.le))
  have hsubg_eq : cycleDualSubgrad d (fun j ω ↦ (P.cycleVal 0 ω (j - 1)).1)
      (fun j ω ↦ (P.cycleVal 0 ω (j - 1)).2) (P.cycleLen 0) μ pStar i =
      d i - P.cycleMean (alg2CoordCons pStar i) := by
    rw [hOLP.cycleDualSubgrad_apply_eq_cycleMean pStar i, P.cycleMean_def, P.cycleMean_def,
      show (fun ω ↦ P.cycleSum (fun x ↦ olpSubgrad d pStar x.1 x.2 i) 0 ω) =
        fun ω ↦ (P.cycleLen 0 ω : ℝ) * d i - P.cycleSum (alg2CoordCons pStar i) 0 ω from
        funext fun ω ↦ by
          rw [P.cycleSum_def, P.cycleSum_def]
          simp only [olpSubgrad_apply, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]; rfl,
      integral_sub (hτ_int.mul_const (d i)) hcs_int, integral_mul_const]
    field_simp [hτ_pos.ne']
  have hle : P.cycleMean (alg2CoordCons pStar i) ≤ d i := by
    have hnn := hOLP.subgrad_nonneg i; rw [hsubg_eq] at hnn; linarith
  have heq : 0 < pStar i → P.cycleMean (alg2CoordCons pStar i) = d i := fun hi ↦ by
    have hc := hOLP.subgrad_comp i; rw [hsubg_eq] at hc
    rcases mul_eq_zero.mp hc with hp | hd0
    · exact absurd hp hi.ne'
    · linarith
  have hlo : (-abar) * ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ ≤
      ∫ ω, P.cycleSum (alg2CoordCons pStar i) 0 ω ∂μ := by
    rw [← integral_const_mul]; exact integral_mono_ae (hτ_int.const_mul (-abar)) hcs_int
      (hcs_bdd.mono fun ω hω ↦ by linarith [(abs_le.mp hω).1])
  have hhi : ∫ ω, P.cycleSum (alg2CoordCons pStar i) 0 ω ∂μ ≤
      abar * ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ := by
    rw [← integral_const_mul]; exact integral_mono_ae hcs_int (hτ_int.const_mul abar)
      (hcs_bdd.mono fun ω hω ↦ (abs_le.mp hω).2)
  refine ⟨hle, heq, ?_⟩; rw [P.cycleMean_def]
  exact abs_le.mpr ⟨(le_div_iff₀ hτ_pos).mpr hlo, (div_le_iff₀ hτ_pos).mpr hhi⟩

/-- Prefix maximum deviation of coordinate-`i` consumption at optimal dual `pStar`. -/
def alg2CoordMaxDev {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m T : ℕ}
    (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T)
    (pStar : EuclideanSpace ℝ (Fin m)) (n : ℕ) (i : Fin m) (ω : Ω) : ℝ :=
  (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun s ↦
    |∑ t ∈ Finset.range s,
      (alg2CoordCons pStar i (P.value t ω) - P.cycleMean (alg2CoordCons pStar i))|)

theorem alg2CoordMaxDev_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m T : ℕ}
    (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T)
    (pStar : EuclideanSpace ℝ (Fin m)) (n : ℕ) (i : Fin m) (ω : Ω) :
    0 ≤ alg2CoordMaxDev P pStar n i ω :=
  le_trans (abs_nonneg _) (Finset.le_sup' (fun s ↦ |∑ t ∈ Finset.range s,
    (alg2CoordCons pStar i (P.value t ω) - P.cycleMean (alg2CoordCons pStar i))|)
    (Finset.mem_range.mpr (Nat.zero_lt_succ n)))

theorem measurable_alg2CoordMaxDev {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m T : ℕ} (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T)
    (pStar : EuclideanSpace ℝ (Fin m)) (n : ℕ) (i : Fin m) :
    Measurable (alg2CoordMaxDev P pStar n i) := by
  rw [show alg2CoordMaxDev P pStar n i = (Finset.range (n + 1)).sup'
      (Finset.nonempty_range_add_one (n := n)) (fun s ω ↦ |∑ t ∈ Finset.range s,
        (alg2CoordCons pStar i (P.value t ω) - P.cycleMean (alg2CoordCons pStar i))|) from
    funext fun ω ↦ by simp [alg2CoordMaxDev, Finset.sup'_apply]]
  exact Finset.measurable_sup' _ fun s _ ↦ continuous_abs.measurable.comp
    (Finset.measurable_sum _ fun t _ ↦
      ((measurable_alg2CoordCons pStar i).comp (P.measurable_value t)).sub_const _)

theorem integrable_alg2CoordMaxDev {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m T : ℕ}
    {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
    {d pStar : EuclideanSpace ℝ (Fin m)} {d_under d_bar rbar abar lamMin lamDens muDens : ℝ}
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    (n : ℕ) (i : Fin m) : Integrable (alg2CoordMaxDev P pStar n i) μ := by
  have hae : ∀ᵐ ω ∂μ, ∀ t ∈ ↑(Finset.range n), ‖(P.value t ω).1‖ ≤ abar :=
    (ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr
      fun t _ ↦ (hOLP.value_ae_bounded t).mono fun _ hx ↦ hx.1
  have hα := (cycleMean_alg2CoordCons_prop hOLP i).2.2
  refine Integrable.of_bound (measurable_alg2CoordMaxDev P pStar n i).aestronglyMeasurable
    ((n : ℝ) * (2 * abar)) (hae.mono fun ω hω ↦ ?_)
  rw [Real.norm_of_nonneg (alg2CoordMaxDev_nonneg P pStar n i ω)]
  refine Finset.sup'_le _ _ fun s hs ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  calc ∑ t ∈ Finset.range s,
        |alg2CoordCons pStar i (P.value t ω) - P.cycleMean (alg2CoordCons pStar i)|
      ≤ ∑ _t ∈ Finset.range s, (2 * abar) := Finset.sum_le_sum fun t ht ↦ (abs_sub _ _).trans (by
        have h1 := abs_alg2CoordCons_le pStar i (hω t (Finset.mem_coe.mpr
          (Finset.mem_range.mpr ((Finset.mem_range.mp ht).trans_le hsn))))
        linarith)
    _ = (s : ℝ) * (2 * abar) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (2 * abar) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsn) (by linarith [hOLP.habar_pos])

theorem integral_alg2CoordMaxDev_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m T : ℕ}
    {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
    {d pStar : EuclideanSpace ℝ (Fin m)} {d_under d_bar rbar abar lamMin lamDens muDens : ℝ}
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    {n : ℕ} (hn : 1 ≤ n) (i : Fin m) :
    ∫ ω, alg2CoordMaxDev P pStar n i ω ∂μ ≤ 6 * abar * (T : ℝ) * Real.sqrt n := by
  have hmax := P.regen_partialSum_max_l1_le (measurable_alg2CoordCons pStar i) hOLP.habar_pos.le
    (hOLP.ha_bdd.mono fun ω hω s hs ↦ abs_alg2CoordCons_le pStar i (hω s hs)) hn
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt n := by
    simpa using Real.sqrt_le_sqrt (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  have h2_le : 2 * abar * (T : ℝ) ≤ 2 * abar * (T : ℝ) * Real.sqrt n :=
    le_mul_of_one_le_right (by positivity [hOLP.habar_pos]) hsqrt1
  change ∫ ω, alg2CoordMaxDev P pStar n i ω ∂μ ≤ _ at hmax; linarith

private lemma sum_fin_lt_eq_range_a2 {n τ : ℕ} (hτn : τ ≤ n) (f : Fin n → ℝ) :
    (∑ t : Fin n, if t.1 < τ then f t else 0) =
      ∑ t ∈ Finset.range τ, if ht : t < n then f ⟨t, ht⟩ else 0 := by
  rw [← Finset.sum_filter]
  exact Finset.sum_bij (fun (j : Fin n) _ ↦ j.1)
    (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun t ht ↦ ⟨⟨t, (Finset.mem_range.mp ht).trans_le hτn⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩)
    (fun j _ ↦ by simp [j.2])

private lemma card_filter_not_lt_a2 (n τ : ℕ) :
    (Finset.univ.filter (fun t : Fin n ↦ ¬ t.1 < τ)).card = n - τ := by
  rw [← Nat.card_Ico τ n]
  exact Finset.card_bij (fun t _ ↦ t.1)
    (fun t ht ↦ Finset.mem_Ico.mpr ⟨not_lt.mp (Finset.mem_filter.mp ht).2, t.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun u hu ↦ ⟨⟨u, (Finset.mem_Ico.mp hu).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mpr (Finset.mem_Ico.mp hu).1⟩, rfl⟩)

private lemma pathwise_prefix_cons_diff_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m T n : ℕ} {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
    {pStar : EuclideanSpace ℝ (Fin m)} {abar : ℝ} (habar : 0 ≤ abar) {ω : Ω}
    (haω : ∀ t < n, ‖(P.value t ω).1‖ ≤ abar)
    (x : Fin n → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin m)) (w τ : ℕ) (hτn : τ ≤ n)
    (hw_zero : ∀ t : Fin n, t.1 < w → x t = 0)
    (hcand : ∀ t : Fin n, w ≤ t.1 → t.1 < τ →
      x t = if ⟪(P.value t.1 ω).1, p t⟫_ℝ < (P.value t.1 ω).2 then 1 else 0) (i : Fin m) :
    |∑ t : Fin n, (if t.1 < τ then x t * (P.value t.1 ω).1 i else 0) -
        ∑ t ∈ Finset.range τ, alg2CoordCons pStar i (P.value t ω)| ≤
      (w : ℝ) * abar + ∑ t : Fin n,
        |alg2CoordCons (p t) i (P.value t.1 ω) - alg2CoordCons pStar i (P.value t.1 ω)| := by
  rw [sum_fin_lt_eq_range_a2 hτn, ← Finset.sum_sub_distrib]
  calc |∑ t ∈ Finset.range τ, ((if ht : t < n then x ⟨t, ht⟩ * (P.value t ω).1 i else 0) -
          alg2CoordCons pStar i (P.value t ω))|
      ≤ ∑ t ∈ Finset.range τ, |(if ht : t < n then x ⟨t, ht⟩ * (P.value t ω).1 i else 0) -
          alg2CoordCons pStar i (P.value t ω)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ Finset.range τ, ((if t < w then abar else 0) + if ht : t < n then
          |alg2CoordCons (p ⟨t, ht⟩) i (P.value t ω) -
            alg2CoordCons pStar i (P.value t ω)| else 0) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have htτ : t < τ := Finset.mem_range.mp ht; have htn : t < n := htτ.trans_le hτn
        simp only [htn, ↓reduceDIte]
        by_cases htw : t < w
        · simp only [hw_zero ⟨t, htn⟩ htw, zero_mul, zero_sub, abs_neg, htw, ↓reduceIte]
          exact (abs_alg2CoordCons_le pStar i (haω t htn)).trans
            (le_add_of_nonneg_right (abs_nonneg _))
        · simp only [hcand ⟨t, htn⟩ (not_lt.mp htw) htτ, mul_comm, htw, ↓reduceIte, zero_add]
          exact le_rfl
    _ ≤ (w : ℝ) * abar + ∑ t : Fin n,
          |alg2CoordCons (p t) i (P.value t.1 ω) - alg2CoordCons pStar i (P.value t.1 ω)| := by
        rw [Finset.sum_add_distrib]
        have hw_le : (∑ t ∈ Finset.range τ, if t < w then abar else 0) ≤ (w : ℝ) * abar := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Finset.card_le_card fun t ht ↦
            Finset.mem_range.mpr (Finset.mem_filter.mp ht).2).trans_eq (Finset.card_range w))) habar
        have hdiff_le : (∑ t ∈ Finset.range τ, if ht : t < n then
              |alg2CoordCons (p ⟨t, ht⟩) i (P.value t ω) -
                alg2CoordCons pStar i (P.value t ω)| else 0) ≤
            ∑ t : Fin n, |alg2CoordCons (p t) i (P.value t.1 ω) -
              alg2CoordCons pStar i (P.value t.1 ω)| := by
          rw [← sum_fin_lt_eq_range_a2 hτn fun t ↦
            |alg2CoordCons (p t) i (P.value t.1 ω) - alg2CoordCons pStar i (P.value t.1 ω)|]
          exact Finset.sum_le_sum fun t _ ↦ by split_ifs <;> simp [abs_nonneg]
        exact add_le_add hw_le hdiff_le

/-- Pathwise remaining-time upper bound `(n - τ)` in terms of maximal deviation and price-error
consumption differences. -/
theorem alg2Pathwise_remTime_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m T n : ℕ}
    {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
    {d pStar : EuclideanSpace ℝ (Fin m)} {d_under d_bar rbar abar lamMin lamDens muDens : ℝ}
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    {ω : Ω} (haω : ∀ t < n, ‖(P.value t ω).1‖ ≤ abar)
    (x : Fin n → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin m)) (w τ : ℕ) (hτn : τ ≤ n)
    (hw_zero : ∀ t : Fin n, t.1 < w → x t = 0)
    (hcand : ∀ t : Fin n, w ≤ t.1 → t.1 < τ →
      x t = if ⟪(P.value t.1 ω).1, p t⟫_ℝ < (P.value t.1 ω).2 then 1 else 0)
    (hdepl : τ < n → ∃ i₀ : Fin m, (n : ℝ) * d i₀ -
      (∑ t : Fin n, if t.1 < τ then x t * (P.value t.1 ω).1 i₀ else 0) < abar) :
    ((n - τ : ℕ) : ℝ) ≤ (abar + ∑ i : Fin m, (alg2CoordMaxDev P pStar n i ω +
      ((w : ℝ) * abar + ∑ t : Fin n, |alg2CoordCons (p t) i (P.value t.1 ω) -
        alg2CoordCons pStar i (P.value t.1 ω)|))) / d_under := by
  have hterm_nn (i : Fin m) : 0 ≤ alg2CoordMaxDev P pStar n i ω + ((w : ℝ) * abar +
      ∑ t : Fin n, |alg2CoordCons (p t) i (P.value t.1 ω) -
        alg2CoordCons pStar i (P.value t.1 ω)|) :=
    add_nonneg (alg2CoordMaxDev_nonneg _ _ _ _ _) (add_nonneg
      (mul_nonneg (Nat.cast_nonneg w) hOLP.habar_pos.le) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  by_cases hτ : τ < n
  · obtain ⟨i₀, hi₀⟩ := hdepl hτ
    have hdiff := (le_abs_self _).trans (pathwise_prefix_cons_diff_le hOLP.habar_pos.le haω x p w τ
      hτn hw_zero hcand (pStar := pStar) i₀)
    have hsplit : ∑ t ∈ Finset.range τ, alg2CoordCons pStar i₀ (P.value t ω) =
        (τ : ℝ) * P.cycleMean (alg2CoordCons pStar i₀) + ∑ t ∈ Finset.range τ,
          (alg2CoordCons pStar i₀ (P.value t ω) - P.cycleMean (alg2CoordCons pStar i₀)) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hdev : ∑ t ∈ Finset.range τ,
          (alg2CoordCons pStar i₀ (P.value t ω) - P.cycleMean (alg2CoordCons pStar i₀)) ≤
        alg2CoordMaxDev P pStar n i₀ ω :=
      (le_abs_self _).trans (Finset.le_sup' (fun s ↦ |∑ t ∈ Finset.range s,
        (alg2CoordCons pStar i₀ (P.value t ω) - P.cycleMean (alg2CoordCons pStar i₀))|)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hτn)))
    have hα_le := mul_le_mul_of_nonneg_left
      (cycleMean_alg2CoordCons_prop hOLP i₀).1 (Nat.cast_nonneg τ)
    have hd_lo := mul_le_mul_of_nonneg_left (hOLP.hd_bounds i₀).1.le (Nat.cast_nonneg (n - τ))
    have hcast : ((n - τ : ℕ) : ℝ) * d i₀ = (n : ℝ) * d i₀ - (τ : ℝ) * d i₀ := by
      rw [Nat.cast_sub hτn, sub_mul]
    have hsum_bd := Finset.single_le_sum (fun i _ ↦ hterm_nn i) (Finset.mem_univ i₀)
    rw [hsplit] at hdiff; exact (le_div_iff₀ hOLP.hd_under_pos).mpr (by linarith)
  · rw [le_antisymm hτn (not_lt.mp hτ), Nat.sub_self, Nat.cast_zero]
    exact div_nonneg (add_nonneg hOLP.habar_pos.le (Finset.sum_nonneg fun i _ ↦ hterm_nn i))
      hOLP.hd_under_pos.le

/-- Pathwise binding-resource leftover upper bound in terms of remaining time, maximal deviation,
and price-error consumption differences. -/
theorem alg2Pathwise_bindingLeftover_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m T n : ℕ}
    {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
    {d pStar : EuclideanSpace ℝ (Fin m)} {d_under d_bar rbar abar lamMin lamDens muDens : ℝ}
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    {ω : Ω} (haω : ∀ t < n, ‖(P.value t ω).1‖ ≤ abar)
    (x : Fin n → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin m)) (w τ : ℕ) (hτn : τ ≤ n)
    (hx01 : ∀ t : Fin n, x t = 0 ∨ x t = 1) (hw_zero : ∀ t : Fin n, t.1 < w → x t = 0)
    (hcand : ∀ t : Fin n, w ≤ t.1 → t.1 < τ →
      x t = if ⟪(P.value t.1 ω).1, p t⟫_ℝ < (P.value t.1 ω).2 then 1 else 0)
    {i : Fin m} (hi : 0 < pStar i) :
    (n : ℝ) * d i - (∑ t : Fin n, x t * (P.value t.1 ω).1 i) ≤
      2 * abar * ((n - τ : ℕ) : ℝ) + alg2CoordMaxDev P pStar n i ω + ((w : ℝ) * abar +
        ∑ t : Fin n, |alg2CoordCons (p t) i (P.value t.1 ω) -
          alg2CoordCons pStar i (P.value t.1 ω)|) := by
  have hpart : (∑ t : Fin n, x t * (P.value t.1 ω).1 i) =
      (∑ t : Fin n, if t.1 < τ then x t * (P.value t.1 ω).1 i else 0) +
      ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ ¬ t.1 < τ), x t * (P.value t.1 ω).1 i := by
    rw [← Finset.sum_filter, Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun t : Fin n ↦ t.1 < τ)]
  have htail : -(∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ ¬ t.1 < τ),
      x t * (P.value t.1 ω).1 i) ≤ ((n - τ : ℕ) : ℝ) * abar := by
    rw [← Finset.sum_neg_distrib]
    refine (Finset.sum_le_sum (g := fun _ ↦ abar) fun t _ ↦ ?_).trans
      (by rw [Finset.sum_const, card_filter_not_lt_a2, nsmul_eq_mul])
    have hnorm : |(P.value t.1 ω).1 i| ≤ abar := by
      simpa only [Real.norm_eq_abs] using
        (PiLp.norm_apply_le (P.value t.1 ω).1 i).trans (haω t.1 t.2)
    rcases hx01 t with hx | hx <;> simp [hx, hOLP.habar_pos.le, (neg_le_abs _).trans hnorm]
  have hdiff := (neg_le_abs _).trans (pathwise_prefix_cons_diff_le hOLP.habar_pos.le haω x p w τ
    hτn hw_zero hcand (pStar := pStar) i)
  have hα_eq := (cycleMean_alg2CoordCons_prop hOLP i).2.1 hi
  have hd_le : d i ≤ abar := hα_eq ▸ (abs_le.mp (cycleMean_alg2CoordCons_prop hOLP i).2.2).2
  have hdev : -(∑ t ∈ Finset.range τ,
      (alg2CoordCons pStar i (P.value t ω) - P.cycleMean (alg2CoordCons pStar i))) ≤
      alg2CoordMaxDev P pStar n i ω :=
    (neg_le_abs _).trans (Finset.le_sup' (fun s ↦ |∑ t ∈ Finset.range s,
      (alg2CoordCons pStar i (P.value t ω) - P.cycleMean (alg2CoordCons pStar i))|)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hτn)))
  have hsplit : (n : ℝ) * d i - ∑ t ∈ Finset.range τ, alg2CoordCons pStar i (P.value t ω) =
      ((n - τ : ℕ) : ℝ) * d i - ∑ t ∈ Finset.range τ,
        (alg2CoordCons pStar i (P.value t ω) - P.cycleMean (alg2CoordCons pStar i)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hα_eq,
      Nat.cast_sub hτn]; ring
  have hrem_d := mul_le_mul_of_nonneg_left hd_le (Nat.cast_nonneg (n - τ))
  rw [hpart]; linarith

private lemma stageLagrangian_sub_linear_le_a2 {m : ℕ} {d pStar a : EuclideanSpace ℝ (Fin m)}
    {r x d_under rbar abar : ℝ} (habar : 0 ≤ abar) (ha : ‖a‖ ≤ abar) (hr : |r| ≤ rbar)
    (hpStar : pStar ∈ omegaP d_under rbar) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    stageLagrangian d pStar a r pStar - (r * x + ⟪d - x • a, pStar⟫_ℝ) ≤
      rbar + rbar * abar / d_under := by
  rw [stageLagrangian_self, olpH_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    show ⟪d, pStar⟫_ℝ + max (r - ⟪a, pStar⟫_ℝ) 0 - (r * x + (⟪d, pStar⟫_ℝ - x * ⟪a, pStar⟫_ℝ)) =
      max (r - ⟪a, pStar⟫_ℝ) 0 - (r - ⟪a, pStar⟫_ℝ) * x by ring]
  have hc : |r - ⟪a, pStar⟫_ℝ| ≤ rbar + rbar * abar / d_under := (abs_sub _ _).trans
    (add_le_add hr ((abs_real_inner_le_norm _ _).trans
      ((mul_le_mul ha (norm_mem_omegaP_le_a2 hpStar) (norm_nonneg _) habar).trans_eq (by ring))))
  refine le_trans ?_ hc
  rcases le_total 0 (r - ⟪a, pStar⟫_ℝ) with h | h
  · rw [max_eq_left h, abs_of_nonneg h]; nlinarith
  · rw [max_eq_right h, abs_of_nonpos h, zero_sub]; nlinarith

/-- Pathwise regret decomposition for the literal warmup-zero rule `alg2LiteralAction`. -/
theorem alg2Literal_pathwise_decomp {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m))
    (r : Fin n → ℝ) {d pStar : EuclideanSpace ℝ (Fin m)} {d_under rbar abar : ℝ}
    (hd_pos : 0 < d_under) (hd : ∀ i, d_under ≤ d i) (_hrbar : 0 ≤ rbar) (habar : 0 ≤ abar)
    (ha_bdd : ∀ t : Fin n, ‖a t‖ ≤ abar) (hr_bdd : ∀ t : Fin n, |r t| ≤ rbar)
    (hpStar : pStar ∈ omegaP d_under rbar) :
    let π := alg2Policy d d_under rbar n
    let τ := alg2LiteralDepletion a r d d_under rbar abar
    offlineOptRev a r d - alg2LiteralRev a r d d_under rbar ≤
      (∑ t : Fin n, (stageLagrangian d pStar (a t) (r t) pStar -
        stageLagrangian d pStar (a t) (r t) (dualPolicyPrice a r d π t))) +
      (rbar + rbar * abar / d_under) * (2 : ℝ) +
      (rbar + rbar * abar / d_under) * ((n - τ : ℕ) : ℝ) +
      (rbar / d_under) * ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i),
        alg2LiteralLeftover a r d d_under rbar n i := by
  intro π τ
  have hd0 : ∀ i, 0 ≤ d i := fun i ↦ hd_pos.le.trans (hd i)
  have hpStar_nn : ∀ i, 0 ≤ pStar i := (mem_omegaP_iff.mp hpStar).1
  have hup := prop_R1_dual_upper_pathwise a r (pStar := pStar) hd0 hpStar_nn
  have hb_eq : ∑ i : Fin m, alg2LiteralLeftover a r d d_under rbar n i * pStar i =
      ∑ t : Fin n, ⟪d - (alg2LiteralAction a r d d_under rbar t) • (a t), pStar⟫_ℝ := by
    calc ∑ i : Fin m, alg2LiteralLeftover a r d d_under rbar n i * pStar i
        = ∑ i : Fin m, ((n : ℝ) * d i - ∑ t : Fin n,
            alg2LiteralAction a r d d_under rbar t * a t i) * pStar i :=
          Finset.sum_congr rfl fun i _ ↦ by
            simp only [alg2LiteralLeftover_def, Fin.is_lt, ↓reduceIte]
      _ = ∑ i : Fin m, ∑ t : Fin n,
            (d i - alg2LiteralAction a r d d_under rbar t * a t i) * pStar i :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ t : Fin n, ⟪d - (alg2LiteralAction a r d d_under rbar t) • (a t), pStar⟫_ℝ := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ ↦ by
            rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
              simp [RCLike.inner_apply, mul_comm]
  let g : Fin n → ℝ := fun t ↦ stageLagrangian d pStar (a t) (r t) pStar -
    (r t * alg2LiteralAction a r d d_under rbar t +
      ⟪d - (alg2LiteralAction a r d d_under rbar t) • (a t), pStar⟫_ℝ)
  have hsplit : offlineOptRev a r d - alg2LiteralRev a r d d_under rbar ≤
      (∑ t : Fin n, g t) + ∑ i : Fin m, alg2LiteralLeftover a r d d_under rbar n i * pStar i := by
    dsimp only [g]; rw [alg2LiteralRev_def, hb_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linarith
  have hpart1 : ∑ t : Fin n, g t = (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t.1 < τ), g t) +
      ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ ¬ t.1 < τ), g t :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin n ↦ t.1 < τ) g).symm
  have hpart2 : ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t.1 < τ), g t =
      (∑ t ∈ (Finset.univ.filter fun t : Fin n ↦ t.1 < τ).filter
        (fun t : Fin n ↦ t.1 < alg2EpochStart n 1), g t) +
      ∑ t ∈ (Finset.univ.filter fun t : Fin n ↦ t.1 < τ).filter
        (fun t : Fin n ↦ ¬ t.1 < alg2EpochStart n 1), g t :=
    (Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun t : Fin n ↦ t.1 < τ)
      (fun t : Fin n ↦ t.1 < alg2EpochStart n 1) g).symm
  have hmid : ∑ t ∈ (Finset.univ.filter fun t : Fin n ↦ t.1 < τ).filter
        (fun t : Fin n ↦ ¬ t.1 < alg2EpochStart n 1), g t ≤
      ∑ t : Fin n, (stageLagrangian d pStar (a t) (r t) pStar -
        stageLagrangian d pStar (a t) (r t) (dualPolicyPrice a r d π t)) := by
    have hcongr : ∑ t ∈ (Finset.univ.filter fun t : Fin n ↦ t.1 < τ).filter
          (fun t : Fin n ↦ ¬ t.1 < alg2EpochStart n 1), g t =
        ∑ t ∈ (Finset.univ.filter fun t : Fin n ↦ t.1 < τ).filter
          (fun t : Fin n ↦ ¬ t.1 < alg2EpochStart n 1),
          (stageLagrangian d pStar (a t) (r t) pStar -
            stageLagrangian d pStar (a t) (r t) (dualPolicyPrice a r d π t)) :=
      Finset.sum_congr rfl fun t ht ↦ by
        obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht; dsimp only [g]
        rw [alg2LiteralAction_eq_cand_of_ge_lt a r d (not_lt.mp ht2) (Finset.mem_filter.mp ht1).2
          (ha_bdd t), stageLagrangian_def d pStar (a t) (r t) (dualPolicyPrice a r d π t)]
    rw [hcongr]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
      fun t _ _ ↦ stageLagrangian_self_sub_nonneg _ _ _ _ _
  have hlin (t : Fin n) : g t ≤ rbar + rbar * abar / d_under :=
    stageLagrangian_sub_linear_le_a2 habar (ha_bdd t) (hr_bdd t) hpStar
      (alg2LiteralAction_nonneg _ _ _ _ _ _) (alg2LiteralAction_le_one _ _ _ _ _ _)
  have hK_nn : 0 ≤ rbar + rbar * abar / d_under := by positivity
  have hwarm_card : ((Finset.univ.filter fun t : Fin n ↦ t.1 < τ).filter
      (fun t : Fin n ↦ t.1 < alg2EpochStart n 1)).card ≤ 2 :=
    (Finset.card_le_card_of_injOn Fin.val (fun t ht ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr
      (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2)) (fun _ _ _ _ h ↦ Fin.ext h)).trans
      (by simpa only [Finset.card_range] using alg2EpochStart_one_le_two n)
  have hwarm : ∑ t ∈ (Finset.univ.filter fun t : Fin n ↦ t.1 < τ).filter
        (fun t : Fin n ↦ t.1 < alg2EpochStart n 1), g t ≤
      (rbar + rbar * abar / d_under) * (2 : ℝ) :=
    (Finset.sum_le_sum fun t _ ↦ hlin t).trans (by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hwarm_card) hK_nn)
  have htail : ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ ¬ t.1 < τ), g t ≤
      (rbar + rbar * abar / d_under) * ((n - τ : ℕ) : ℝ) :=
    (Finset.sum_le_sum fun t _ ↦ hlin t).trans
      (by rw [Finset.sum_const, nsmul_eq_mul, card_filter_not_lt_a2, mul_comm])
  have hrem : ∑ i : Fin m, alg2LiteralLeftover a r d d_under rbar n i * pStar i ≤
      (rbar / d_under) * ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i),
        alg2LiteralLeftover a r d d_under rbar n i := by
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ 0 < pStar i),
        alg2LiteralLeftover a r d d_under rbar n i * pStar i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp [le_antisymm (not_lt.mp (Finset.mem_filter.mp hi).2) (hpStar_nn i)]
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin m ↦ 0 < pStar i), hzero, add_zero]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hbi_nn : 0 ≤ alg2LiteralLeftover a r d d_under rbar n i :=
      alg2LiteralLeftover_nonneg a r hd0 d_under rbar n i
    rw [mul_comm (rbar / d_under)]
    exact mul_le_mul_of_nonneg_left ((Finset.single_le_sum (fun j _ ↦ hpStar_nn j)
      (Finset.mem_univ i)).trans (mem_omegaP_iff.mp hpStar).2) hbi_nn
  linarith

end PostCycleConsAndPathwiseDepletion

end Papers.arxiv_2209_08657

end
end
