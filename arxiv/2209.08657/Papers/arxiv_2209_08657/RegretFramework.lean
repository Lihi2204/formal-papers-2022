module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Owen Shen, "Online Regenerative Learning", arXiv:2209.08657 (v2), https://arxiv.org/abs/2209.08657.
Original paper copyright (c) 2022 Owen Shen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2209_08657.StageLagrangian

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Independence.InfinitePi

/-!
# Regret Decomposition and Epoch-Wise Regret Bounds

Pathwise regret decomposition (`regret_pathwise_decomp`), expected decomposition, and repaired
Theorem 4.4 and Corollary 4.5 for constant and epoch-partitioned dual
policies via post-cycle independence (`thm_R2_const_policy`, `thm_R2_repaired_epoch_sharp`,
`thm_R2_repaired_epoch`, `cor_45_repaired_stopping`) for Owen Shen,
*Online Regenerative Learning* (`arXiv:2209.08657v2`), under standard Lean axioms.

## Source correspondence
- `main.tex` (`arXiv:2209.08657v2`):
  - Thm. 4.4 & Cor. 4.5 (L660–674, L1517–1553): `regret_pathwise_decomp`,
    `thm_R2_const_policy`, `thm_R2_repaired_epoch`, `cor_45_repaired_stopping`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_08657

open Finset Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

private lemma inner_eq_sum_rf {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    ⟪u, v⟫_ℝ = ∑ i, u i * v i := by
  rw [PiLp.inner_apply]; exact sum_congr rfl fun i _ ↦ by simp [mul_comm]

private lemma norm_le_sum_of_nonneg_rf {m : ℕ} {p : EuclideanSpace ℝ (Fin m)}
    (hp : ∀ i, 0 ≤ p i) : ‖p‖ ≤ ∑ i : Fin m, p i := by
  refine le_of_sq_le_sq ?_ (sum_nonneg fun i _ ↦ hp i)
  rw [EuclideanSpace.real_norm_sq_eq, sq]
  calc ∑ i, p i ^ 2 = ∑ i, p i * p i := by simp_rw [sq]
    _ ≤ ∑ i, (∑ j, p j) * p i := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (single_le_sum (fun j _ ↦ hp j) (mem_univ i)) (hp i)
    _ = (∑ j, p j) * (∑ i, p i) := by rw [← mul_sum]

private lemma norm_mem_omegaP_le {m : ℕ} {d_under rbar : ℝ} {p : EuclideanSpace ℝ (Fin m)}
    (hp : p ∈ omegaP d_under rbar) : ‖p‖ ≤ rbar / d_under :=
  (mem_omegaP_iff.mp hp |> fun h ↦ (norm_le_sum_of_nonneg_rf h.1).trans h.2)

private lemma abs_apply_le_norm_rf {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    |x i| ≤ ‖x‖ :=
  le_of_sq_le_sq (by
    rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
    exact single_le_sum (fun j _ ↦ sq_nonneg _) (mem_univ i)) (norm_nonneg x)

private lemma measurable_nat_index_rf {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {F : ℕ → Ω → β} (hF : ∀ k, Measurable (F k)) {κ : Ω → ℕ} (hκ : Measurable κ) :
    Measurable (fun ω ↦ F (κ ω) ω) := fun s hs ↦ by
  rw [show (fun ω ↦ F (κ ω) ω) ⁻¹' s = ⋃ k : ℕ, (κ ⁻¹' {k}) ∩ (F k ⁻¹' s) by ext ω; simp]
  exact MeasurableSet.iUnion fun k ↦ (hκ (measurableSet_singleton k)).inter (hF k hs)

private lemma card_filter_not_lt (n τ : ℕ) :
    (Finset.univ.filter (fun t : Fin n ↦ ¬ t.1 < τ)).card = n - τ := by
  rw [← Nat.card_Ico τ n]
  exact Finset.card_bij (fun t _ ↦ t.1)
    (fun t ht ↦ mem_Ico.mpr ⟨not_lt.mp (mem_filter.mp ht).2, t.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun u hu ↦ ⟨⟨u, (mem_Ico.mp hu).2⟩,
      mem_filter.mpr ⟨mem_univ _, not_lt.mpr (mem_Ico.mp hu).1⟩, rfl⟩)

/-! ### 4. Pathwise Regret Decomposition, Theorem R2 Counterexample, and Repaired Bounds -/

section RegretBounds

variable {m n : ℕ}

private lemma norm_sub_le_two_div {d_under rbar : ℝ} {p pStar : EuclideanSpace ℝ (Fin m)}
    (hp : p ∈ omegaP d_under rbar) (hpStar : pStar ∈ omegaP d_under rbar) :
    ‖p - pStar‖ ≤ 2 * (rbar / d_under) :=
  (norm_sub_le _ _).trans ((add_le_add (norm_mem_omegaP_le hp)
    (norm_mem_omegaP_le hpStar)).trans_eq (by ring))

private lemma stageLagrangian_sub_linear_le {d pStar a : EuclideanSpace ℝ (Fin m)}
    {r x d_under rbar abar : ℝ} (habar : 0 ≤ abar) (ha : ‖a‖ ≤ abar) (hr : |r| ≤ rbar)
    (hpStar : pStar ∈ omegaP d_under rbar) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    stageLagrangian d pStar a r pStar - (r * x + ⟪d - x • a, pStar⟫_ℝ) ≤
      rbar + rbar * abar / d_under := by
  rw [stageLagrangian_self, olpH_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    show ⟪d, pStar⟫_ℝ + max (r - ⟪a, pStar⟫_ℝ) 0 - (r * x + (⟪d, pStar⟫_ℝ - x * ⟪a, pStar⟫_ℝ)) =
      max (r - ⟪a, pStar⟫_ℝ) 0 - (r - ⟪a, pStar⟫_ℝ) * x by ring]
  have hc : |r - ⟪a, pStar⟫_ℝ| ≤ rbar + rbar * abar / d_under := (abs_sub _ _).trans
    (add_le_add hr ((abs_real_inner_le_norm _ _).trans
      ((mul_le_mul ha (norm_mem_omegaP_le hpStar) (norm_nonneg _) habar).trans_eq (by ring))))
  refine le_trans ?_ hc
  rcases le_total 0 (r - ⟪a, pStar⟫_ℝ) with h | h
  · rw [max_eq_left h, abs_of_nonneg h]; nlinarith
  · rw [max_eq_right h, abs_of_nonpos h, zero_sub]; nlinarith

/-- **Pathwise regret decomposition**: for any `dualBasedPolicy`, any `τ ≤ depletionTime ... abar`,
and bounded `(a, r)` with `pStar ∈ omegaP d_under rbar`, the regret splits into stagewise
Lagrangian gaps on `t < τ`, remaining-time penalty `(rbar + rbar * abar / d_under) * (n - τ)`,
and binding-constraint waste `(rbar / d_under) * ∑_{i ∈ I_B} b_{n, i}`. -/
theorem regret_pathwise_decomp (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    {d pStar : EuclideanSpace ℝ (Fin m)} (π : DualBasedPolicy m) {d_under rbar abar : ℝ}
    (hd_pos : 0 < d_under) (hd : ∀ i, d_under ≤ d i) (_hrbar : 0 ≤ rbar) (habar : 0 ≤ abar)
    (ha_bdd : ∀ t : Fin n, ‖a t‖ ≤ abar) (hr_bdd : ∀ t : Fin n, |r t| ≤ rbar)
    (hpStar : pStar ∈ omegaP d_under rbar) {τ : ℕ}
    (hτ : τ ≤ depletionTime a r d π abar) :
    offlineOptRev a r d - dualPolicyRev a r d π ≤
      (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t.1 < τ),
        (stageLagrangian d pStar (a t) (r t) pStar -
          stageLagrangian d pStar (a t) (r t) (dualPolicyPrice a r d π t))) +
      (rbar + rbar * abar / d_under) * ((n - τ : ℕ) : ℝ) +
      (rbar / d_under) * ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i),
        dualPolicyLeftover a r d π n i := by
  have hd0 : ∀ i, 0 ≤ d i := fun i ↦ hd_pos.le.trans (hd i)
  have hpStar_nn : ∀ i, 0 ≤ pStar i := (mem_omegaP_iff.mp hpStar).1
  have hup := prop_R1_dual_upper_pathwise a r (pStar := pStar) hd0 hpStar_nn
  have hb_eq : ⟪dualPolicyLeftover a r d π n, pStar⟫_ℝ =
      ∑ t : Fin n, ⟪d - (dualPolicyAction a r d π t) • (a t), pStar⟫_ℝ := by
    rw [dualPolicyLeftover_def, inner_sub_left, sum_inner, show ⟪(n : ℝ) • d, pStar⟫_ℝ =
      ∑ _t : Fin n, ⟪d, pStar⟫_ℝ by simp [inner_smul_left, nsmul_eq_mul], ← sum_sub_distrib]
    exact sum_congr rfl fun t _ ↦ by simp [t.2, inner_sub_left]
  have hsplit : offlineOptRev a r d - dualPolicyRev a r d π ≤
      (∑ t : Fin n, (stageLagrangian d pStar (a t) (r t) pStar -
        (r t * dualPolicyAction a r d π t + ⟪d - (dualPolicyAction a r d π t) • (a t), pStar⟫_ℝ)))
        + ⟪dualPolicyLeftover a r d π n, pStar⟫_ℝ := by
    rw [dualPolicyRev_def, sum_sub_distrib, sum_add_distrib, ← hb_eq]; linarith
  have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin n ↦ t.1 < τ)
    fun t ↦ stageLagrangian d pStar (a t) (r t) pStar - (r t * dualPolicyAction a r d π t +
      ⟪d - (dualPolicyAction a r d π t) • (a t), pStar⟫_ℝ)).symm
  have hhead : ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t.1 < τ),
        (stageLagrangian d pStar (a t) (r t) pStar - (r t * dualPolicyAction a r d π t +
          ⟪d - (dualPolicyAction a r d π t) • (a t), pStar⟫_ℝ)) =
      ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t.1 < τ),
        (stageLagrangian d pStar (a t) (r t) pStar -
          stageLagrangian d pStar (a t) (r t) (dualPolicyPrice a r d π t)) :=
    sum_congr rfl fun t ht ↦ by
      rw [dualPolicyAction_eq_candidate_of_lt_depletionTime
        (lt_of_lt_of_le (mem_filter.mp ht).2 hτ) (ha_bdd t),
        stageLagrangian_def d pStar (a t) (r t) (dualPolicyPrice a r d π t)]
  have htail : ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ ¬ t.1 < τ),
        (stageLagrangian d pStar (a t) (r t) pStar - (r t * dualPolicyAction a r d π t +
          ⟪d - (dualPolicyAction a r d π t) • (a t), pStar⟫_ℝ)) ≤
      (rbar + rbar * abar / d_under) * ((n - τ : ℕ) : ℝ) :=
    (sum_le_sum fun t _ ↦ stageLagrangian_sub_linear_le habar (ha_bdd t) (hr_bdd t) hpStar
      (dualPolicyAction_nonneg _ _ _ _ _) (dualPolicyAction_le_one _ _ _ _ _)).trans
      (by rw [sum_const, nsmul_eq_mul, card_filter_not_lt, mul_comm])
  have hrem : ⟪dualPolicyLeftover a r d π n, pStar⟫_ℝ ≤
      (rbar / d_under) * ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i),
        dualPolicyLeftover a r d π n i := by
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ 0 < pStar i),
        dualPolicyLeftover a r d π n i * pStar i = 0 := sum_eq_zero fun i hi ↦ by
      simp [le_antisymm (not_lt.mp (mem_filter.mp hi).2) (hpStar_nn i)]
    rw [inner_eq_sum_rf, mul_sum,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ 0 < pStar i),
      hzero, add_zero]
    refine sum_le_sum fun i _ ↦ ?_
    rw [mul_comm (rbar / d_under)]
    exact mul_le_mul_of_nonneg_left ((single_le_sum (fun j _ ↦ hpStar_nn j) (mem_univ i)).trans
      (mem_omegaP_iff.mp hpStar).2) (dualPolicyLeftover_nonneg a r hd0 π n i)
  linarith

theorem integrable_offlineOptRev_proc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ}
    (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T)
    (d : EuclideanSpace ℝ (Fin m)) (hd0 : ∀ i, 0 < d i) {rbar : ℝ}
    (hr_bdd : ∀ s < n, ∀ᵐ ω ∂μ, |(P.value s ω).2| ≤ rbar) :
    Integrable (fun ω ↦ offlineOptRev (fun j : Fin n ↦ (P.value j.1 ω).1)
      (fun j : Fin n ↦ (P.value j.1 ω).2) d) μ :=
  Integrable.of_bound ((measurable_offlineOptRev hd0).comp
    (measurable_procPair P n)).aestronglyMeasurable ((n : ℝ) * rbar)
    ((ae_all_iff.mpr fun t : Fin n ↦ hr_bdd t.1 t.2).mono fun ω hrω ↦ by
      rw [Real.norm_of_nonneg (offlineOptRev_nonneg _ _ fun i ↦ (hd0 i).le)]
      exact (offlineOptRev_le_sum_abs _ _ fun i ↦ (hd0 i).le).trans
        ((sum_le_sum fun j _ ↦ hrω j).trans_eq (by simp [nsmul_eq_mul])))

theorem integrable_dualPolicyRev_proc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ}
    (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T)
    (d : EuclideanSpace ℝ (Fin m)) (π : DualBasedPolicy m) {rbar : ℝ}
    (hr_bdd : ∀ s < n, ∀ᵐ ω ∂μ, |(P.value s ω).2| ≤ rbar) :
    Integrable (fun ω ↦ dualPolicyRev (fun j : Fin n ↦ (P.value j.1 ω).1)
      (fun j : Fin n ↦ (P.value j.1 ω).2) d π) μ :=
  Integrable.of_bound ((measurable_dualPolicyRev d π).comp
    (measurable_procPair P n)).aestronglyMeasurable ((n : ℝ) * rbar)
    ((ae_all_iff.mpr fun t : Fin n ↦ hr_bdd t.1 t.2).mono fun ω hrω ↦ by
      rw [Real.norm_eq_abs, dualPolicyRev_def]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun t _ ↦ ?_).trans_eq
        (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]))
      rw [abs_mul, abs_of_nonneg (dualPolicyAction_nonneg _ _ _ _ _)]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (dualPolicyAction_le_one _ _ _ _ _)).trans (hrω t))

theorem integrable_remTime_proc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (n : ℕ) {τ : Ω → ℕ} (hτ : Measurable τ) :
    Integrable (fun ω ↦ ((n - τ ω : ℕ) : ℝ)) μ :=
  Integrable.of_bound (measurable_from_top.comp (measurable_const.sub hτ)).aestronglyMeasurable n
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact Nat.cast_le.mpr (Nat.sub_le _ _))

theorem integrable_leftoverSum_proc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ}
    (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T)
    (d pStar : EuclideanSpace ℝ (Fin m)) (π : DualBasedPolicy m)
    (hd0 : ∀ i, 0 ≤ d i) {abar : ℝ} (habar : 0 ≤ abar)
    (ha_bdd : ∀ s < n, ∀ᵐ ω ∂μ, ‖(P.value s ω).1‖ ≤ abar) :
    Integrable (fun ω ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i),
      dualPolicyLeftover (fun j : Fin n ↦ (P.value j.1 ω).1)
        (fun j : Fin n ↦ (P.value j.1 ω).2) d π n i) μ :=
  integrable_finsetSum _ fun i _ ↦ Integrable.of_bound
    (((measurable_dualPolicyLeftover_coord d π n i).comp
      (measurable_procPair P n))).aestronglyMeasurable ((n : ℝ) * d i + (n : ℝ) * abar)
    ((ae_all_iff.mpr fun t : Fin n ↦ ha_bdd t.1 t.2).mono fun ω haω ↦ by
      rw [Real.norm_of_nonneg (dualPolicyLeftover_nonneg _ _ hd0 _ _ _), dualPolicyLeftover_def,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have hsum_apply : (∑ j : Fin n, if j.1 < n then
          dualPolicyAction (fun j : Fin n ↦ (P.value j.1 ω).1)
            (fun j : Fin n ↦ (P.value j.1 ω).2) d π j • (P.value j.1 ω).1 else 0) i =
          ∑ j : Fin n, if j.1 < n then
            dualPolicyAction (fun j : Fin n ↦ (P.value j.1 ω).1)
              (fun j : Fin n ↦ (P.value j.1 ω).2) d π j * (P.value j.1 ω).1 i else 0 := by
        simp [smul_eq_mul]
      have hneg : -(∑ j : Fin n, if j.1 < n then
          dualPolicyAction (fun j : Fin n ↦ (P.value j.1 ω).1)
            (fun j : Fin n ↦ (P.value j.1 ω).2) d π j * (P.value j.1 ω).1 i else 0) ≤
          (n : ℝ) * abar := by
        rw [← Finset.sum_neg_distrib]
        refine (sum_le_sum fun j _ ↦ ?_).trans_eq
          (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul])
        split_ifs
        · have : -(P.value j.1 ω).1 i ≤ abar :=
            (neg_le_abs _).trans ((abs_apply_le_norm_rf _ _).trans (haω j))
          nlinarith [dualPolicyAction_nonneg (fun j : Fin n ↦ (P.value j.1 ω).1)
            (fun j : Fin n ↦ (P.value j.1 ω).2) d π j, dualPolicyAction_le_one
            (fun j : Fin n ↦ (P.value j.1 ω).1) (fun j : Fin n ↦ (P.value j.1 ω).2) d π j]
        · simp [habar]
      rw [hsum_apply]; linarith)

theorem regret_expected_decomp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ}
    (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T)
    (d pStar : EuclideanSpace ℝ (Fin m)) (π : DualBasedPolicy m) {d_under rbar abar : ℝ}
    (hd_pos : 0 < d_under) (hd : ∀ i, d_under ≤ d i) (hrbar : 0 ≤ rbar) (habar : 0 ≤ abar)
    (hpStar : pStar ∈ omegaP d_under rbar)
    (ha_bdd : ∀ s < n, ∀ᵐ ω ∂μ, ‖(P.value s ω).1‖ ≤ abar)
    (hr_bdd : ∀ s < n, ∀ᵐ ω ∂μ, |(P.value s ω).2| ≤ rbar)
    (hgap_int : ∀ t : Fin n, Integrable (fun ω ↦
      stageLagrangian d pStar (P.value t.1 ω).1 (P.value t.1 ω).2 pStar -
        stageLagrangian d pStar (P.value t.1 ω).1 (P.value t.1 ω).2
          (dualPolicyPrice (fun j : Fin n ↦ (P.value j.1 ω).1)
            (fun j : Fin n ↦ (P.value j.1 ω).2) d π t)) μ) :
    regret P d π n ≤
      (∑ t : Fin n, ∫ ω, (stageLagrangian d pStar (P.value t.1 ω).1 (P.value t.1 ω).2 pStar -
        stageLagrangian d pStar (P.value t.1 ω).1 (P.value t.1 ω).2
          (dualPolicyPrice (fun j : Fin n ↦ (P.value j.1 ω).1)
            (fun j : Fin n ↦ (P.value j.1 ω).2) d π t)) ∂μ) +
      (rbar + rbar * abar / d_under) * ∫ ω, ((n - depletionTime
        (fun j : Fin n ↦ (P.value j.1 ω).1)
        (fun j : Fin n ↦ (P.value j.1 ω).2) d π abar : ℕ) : ℝ) ∂μ +
      (rbar / d_under) * ∫ ω, ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i),
        dualPolicyLeftover (fun j : Fin n ↦ (P.value j.1 ω).1)
          (fun j : Fin n ↦ (P.value j.1 ω).2) d π n i ∂μ := by
  have hd0 : ∀ i, 0 < d i := fun i ↦ lt_of_lt_of_le hd_pos (hd i)
  have hint_rem := integrable_remTime_proc (μ := μ) n
    ((measurable_depletionTime d π abar).comp (measurable_procPair P n))
  dsimp only [Function.comp_def] at hint_rem
  have hint_b := integrable_leftoverSum_proc P d pStar π (fun i ↦ (hd0 i).le) habar ha_bdd
  have hs := integrable_finsetSum Finset.univ fun t _ ↦ hgap_int t
  have hae := (ae_all_iff.mpr fun t : Fin n ↦ ha_bdd t.1 t.2).and
    (ae_all_iff.mpr fun t : Fin n ↦ hr_bdd t.1 t.2)
  have h12 : Integrable (fun ω ↦
      (∑ t : Fin n, (stageLagrangian d pStar (P.value t.1 ω).1 (P.value t.1 ω).2 pStar -
        stageLagrangian d pStar (P.value t.1 ω).1 (P.value t.1 ω).2
          (dualPolicyPrice (fun j : Fin n ↦ (P.value j.1 ω).1)
            (fun j : Fin n ↦ (P.value j.1 ω).2) d π t))) +
      (rbar + rbar * abar / d_under) * ((n - depletionTime
        (fun j : Fin n ↦ (P.value j.1 ω).1)
        (fun j : Fin n ↦ (P.value j.1 ω).2) d π abar : ℕ) : ℝ)) μ :=
    hs.add (hint_rem.const_mul (rbar + rbar * abar / d_under))
  have h123 : Integrable (fun ω ↦
      ((∑ t : Fin n, (stageLagrangian d pStar (P.value t.1 ω).1 (P.value t.1 ω).2 pStar -
        stageLagrangian d pStar (P.value t.1 ω).1 (P.value t.1 ω).2
          (dualPolicyPrice (fun j : Fin n ↦ (P.value j.1 ω).1)
            (fun j : Fin n ↦ (P.value j.1 ω).2) d π t))) +
      (rbar + rbar * abar / d_under) * ((n - depletionTime
        (fun j : Fin n ↦ (P.value j.1 ω).1)
        (fun j : Fin n ↦ (P.value j.1 ω).2) d π abar : ℕ) : ℝ)) +
      (rbar / d_under) * ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i),
        dualPolicyLeftover (fun j : Fin n ↦ (P.value j.1 ω).1)
          (fun j : Fin n ↦ (P.value j.1 ω).2) d π n i) μ :=
    h12.add (hint_b.const_mul (rbar / d_under))
  rw [regret_def]
  refine (integral_mono_ae ((integrable_offlineOptRev_proc P d hd0 hr_bdd).sub
    (integrable_dualPolicyRev_proc P d π hr_bdd)) h123
    (hae.mono fun ω ⟨haω, hrω⟩ ↦ (regret_pathwise_decomp (fun j : Fin n ↦ (P.value j.1 ω).1)
      (fun j : Fin n ↦ (P.value j.1 ω).2) π hd_pos hd hrbar habar haω hrω hpStar le_rfl).trans
      (add_le_add (add_le_add (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun _ _ _ ↦ stageLagrangian_self_sub_nonneg _ _ _ _ _) le_rfl) le_rfl))).trans_eq ?_
  rw [integral_add h12 (hint_b.const_mul (rbar / d_under)),
    integral_add hs (hint_rem.const_mul (rbar + rbar * abar / d_under)),
    MeasureTheory.integral_finsetSum Finset.univ fun t _ ↦ hgap_int t,
    integral_const_mul, integral_const_mul]

/-- **Repaired Theorem R2 (constant dual policy `p_t = p*`)**: when `π` constantly uses `pStar`,
regret satisfies `Δ_n(π) ≤ K * E[(n - τ_ā) + ∑_{i ∈ I_B} b_{n, i}]` with zero `T`-boundary term. -/
theorem thm_R2_const_policy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : ℕ} (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T)
    (d pStar : EuclideanSpace ℝ (Fin m)) (π : DualBasedPolicy m) {d_under rbar abar : ℝ}
    (hd_pos : 0 < d_under) (hd : ∀ i, d_under ≤ d i) (hrbar : 0 ≤ rbar) (habar : 0 ≤ abar)
    (hpStar : pStar ∈ omegaP d_under rbar) (hconst : ∀ t h, π.priceRule t h = pStar)
    (ha_bdd : ∀ t < n, ∀ᵐ ω ∂μ, ‖(P.value t ω).1‖ ≤ abar)
    (hr_bdd : ∀ t < n, ∀ᵐ ω ∂μ, |(P.value t ω).2| ≤ rbar) :
    let K := max (rbar + rbar * abar / d_under) (rbar / d_under)
    regret P d π n ≤ K * ∫ ω, (((n - depletionTime
      (fun j : Fin n ↦ (P.value j.1 ω).1) (fun j : Fin n ↦ (P.value j.1 ω).2)
      d π abar : ℕ) : ℝ) + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i),
      dualPolicyLeftover (fun j : Fin n ↦ (P.value j.1 ω).1)
        (fun j : Fin n ↦ (P.value j.1 ω).2) d π n i) ∂μ := by
  intro K
  have hzero (t : Fin n) (ω : Ω) :
      stageLagrangian d pStar (P.value t.1 ω).1 (P.value t.1 ω).2 pStar -
        stageLagrangian d pStar (P.value t.1 ω).1 (P.value t.1 ω).2
          (dualPolicyPrice (fun j : Fin n ↦ (P.value j.1 ω).1)
            (fun j : Fin n ↦ (P.value j.1 ω).2) d π t) = 0 := by
    rw [dualPolicyPrice_def, hconst, sub_self]
  have hdec := regret_expected_decomp P d pStar π hd_pos hd hrbar habar hpStar ha_bdd hr_bdd
    fun t ↦ (integrable_zero _ _ _).congr (Eventually.of_forall fun ω ↦ (hzero t ω).symm)
  simp_rw [hzero, integral_zero, sum_const_zero, zero_add] at hdec
  have hint_rem := integrable_remTime_proc (μ := μ) n
    ((measurable_depletionTime d π abar).comp (measurable_procPair P n))
  have hint_b := integrable_leftoverSum_proc P d pStar π
    (fun i ↦ hd_pos.le.trans (hd i)) habar ha_bdd
  dsimp only [Function.comp_def] at hint_rem
  rw [integral_add hint_rem hint_b]
  have h1 : 0 ≤ ∫ ω, ((n - depletionTime (fun j : Fin n ↦ (P.value j.1 ω).1)
      (fun j : Fin n ↦ (P.value j.1 ω).2) d π abar : ℕ) : ℝ) ∂μ :=
    integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have h2 : 0 ≤ ∫ ω, ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i),
      dualPolicyLeftover (fun j : Fin n ↦ (P.value j.1 ω).1)
        (fun j : Fin n ↦ (P.value j.1 ω).2) d π n i ∂μ :=
    integral_nonneg fun _ ↦ sum_nonneg fun i _ ↦
      dualPolicyLeftover_nonneg _ _ (fun j ↦ hd_pos.le.trans (hd j)) _ _ _
  nlinarith [le_max_left (rbar + rbar * abar / d_under) (rbar / d_under),
    le_max_right (rbar + rbar * abar / d_under) (rbar / d_under)]

private def seqArrival {α : Type*} (v : ℕ → ℕ × (ℕ → α)) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, (v j).1

private def seqRenewalCount {α : Type*} (v : ℕ → ℕ × (ℕ → α)) (Δ : ℕ) : ℕ :=
  ∑ k ∈ Finset.range Δ, if seqArrival v (k + 1) ≤ Δ then 1 else 0

private def seqValue {α : Type*} (v : ℕ → ℕ × (ℕ → α)) (Δ : ℕ) : α :=
  (v (seqRenewalCount v Δ)).2 (Δ - seqArrival v (seqRenewalCount v Δ))

private lemma seqArrival_succ {α : Type*} (v : ℕ → ℕ × (ℕ → α)) (k : ℕ) :
    seqArrival v (k + 1) = seqArrival v k + (v k).1 := by simp [seqArrival, Finset.sum_range_succ]

private lemma seqArrival_strictMono {α : Type*} {v : ℕ → ℕ × (ℕ → α)} (hv : ∀ j, 1 ≤ (v j).1) :
    StrictMono (seqArrival v) :=
  strictMono_nat_of_lt_succ fun k ↦ by rw [seqArrival_succ]; exact Nat.lt_add_of_pos_right (hv k)

private lemma id_le_seqArrival {α : Type*} {v : ℕ → ℕ × (ℕ → α)} (hv : ∀ j, 1 ≤ (v j).1)
    (k : ℕ) : k ≤ seqArrival v k := by
  induction k with
  | zero => simp [seqArrival]
  | succ m ih => rw [seqArrival_succ]; have := hv m; omega

private lemma seqArrival_seqRenewalCount_bounds {α : Type*} {v : ℕ → ℕ × (ℕ → α)}
    (hv : ∀ j, 1 ≤ (v j).1) (Δ : ℕ) :
    seqArrival v (seqRenewalCount v Δ) ≤ Δ ∧ Δ < seqArrival v (seqRenewalCount v Δ + 1) := by
  classical
  have hex : ∃ k, ¬ seqArrival v (k + 1) ≤ Δ := ⟨Δ, by have := id_le_seqArrival hv (Δ + 1); omega⟩
  let m := Nat.find hex
  have hm_not : Δ < seqArrival v (m + 1) := Nat.lt_of_not_ge (Nat.find_spec hex)
  have hm_le : m ≤ Δ := Nat.find_min' hex (by have := id_le_seqArrival hv (Δ + 1); omega)
  have hS : (Finset.range Δ).filter (fun k ↦ seqArrival v (k + 1) ≤ Δ) = Finset.range m := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨_, hk⟩ ↦ Nat.lt_of_not_le fun hmk ↦ absurd
      (((seqArrival_strictMono hv).monotone (Nat.succ_le_succ hmk)).trans hk)
      (not_le.mpr hm_not), fun hk ↦ ⟨hk.trans_le hm_le, Nat.find_min hex hk |> not_not.mp⟩⟩
  have hrc : seqRenewalCount v Δ = m := by
    rw [seqRenewalCount, ← Finset.card_filter, hS, Finset.card_range]
  rw [hrc]; refine ⟨?_, hm_not⟩
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · simp [h0, seqArrival]
  · have hle : seqArrival v (m - 1 + 1) ≤ Δ := not_not.mp (Nat.find_min hex (Nat.sub_lt hm one_pos))
    rwa [Nat.sub_add_cancel hm] at hle

private lemma measurable_seqValue {α : Type*} [MeasurableSpace α] (Δ : ℕ) :
    Measurable (fun v : ℕ → ℕ × (ℕ → α) ↦ seqValue v Δ) := by
  have harr (k : ℕ) : Measurable (fun v : ℕ → ℕ × (ℕ → α) ↦ seqArrival v k) :=
    Finset.measurable_sum _ fun j _ ↦ measurable_fst.comp (measurable_pi_apply j)
  exact measurable_nat_index_rf (fun k ↦ measurable_nat_index_rf
    (fun s ↦ (measurable_pi_apply s).comp (measurable_snd.comp (measurable_pi_apply k)))
    (measurable_const.sub (harr k))) (Finset.measurable_sum _ fun k _ ↦ Measurable.ite
      (measurableSet_le (harr (k + 1)) measurable_const) measurable_const measurable_const)

private lemma seqValue_orig_eq {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace α] {T : ℕ} (P : DiscreteRegenerativeProcess Ω μ α T) (Δ : ℕ) (ω : Ω) :
    seqValue (fun j ↦ (P.cycleLen j ω, P.cycleVal j ω)) Δ = P.value Δ ω := by
  have harr (k : ℕ) : seqArrival (fun j ↦ (P.cycleLen j ω, P.cycleVal j ω)) k =
      P.arrivalTime k ω := by rw [seqArrival, P.arrivalTime_def]
  have hrc : seqRenewalCount (fun j ↦ (P.cycleLen j ω, P.cycleVal j ω)) Δ =
      P.renewalCount Δ ω := by simp only [seqRenewalCount, P.renewalCount_def, harr]
  rw [seqValue, P.value_def, hrc, harr]

private lemma seqValue_postCycle_eq {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace α] {T : ℕ} (P : DiscreteRegenerativeProcess Ω μ α T)
    (u₀ t : ℕ) (ω : Ω) (ht : P.arrivalTime (P.renewalCount u₀ ω + 1) ω ≤ t) :
    let K := P.renewalCount u₀ ω + 1
    let V := fun j ↦ (P.cycleLen (K + j) ω, P.cycleVal (K + j) ω)
    P.value t ω = seqValue V (t - P.arrivalTime K ω) := by
  intro K V; change P.arrivalTime K ω ≤ t at ht
  have harr (k : ℕ) : P.arrivalTime (K + k) ω = P.arrivalTime K ω + seqArrival V k := by
    induction k with
    | zero => simp [seqArrival]
    | succ k ih => rw [← Nat.add_assoc, P.arrivalTime_succ, ih, seqArrival_succ]; dsimp [V]; omega
  have hbd := seqArrival_seqRenewalCount_bounds
    (fun j ↦ show 1 ≤ (V j).1 from P.cycleLen_pos (K + j) ω) (t - P.arrivalTime K ω)
  set r := seqRenewalCount V (t - P.arrivalTime K ω)
  have hr1 : seqArrival V r ≤ t - P.arrivalTime K ω := hbd.1
  have hr2 : t - P.arrivalTime K ω < seqArrival V (r + 1) := hbd.2
  have hrc : P.renewalCount t ω = K + r := P.renewalCount_eq_iff.mpr
    ⟨by rw [harr r]; omega, by rw [Nat.add_assoc, harr (r + 1)]; omega⟩
  rw [P.value_def, hrc, harr r, seqValue]; dsimp only [V]; rw [Nat.sub_add_eq]

private lemma epoch_postCycle_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ}
    (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T)
    (d pStar : EuclideanSpace ℝ (Fin m)) (π : DualBasedPolicy m) {d_under rbar abar muDens : ℝ}
    (habar : 0 ≤ abar) (hmuDens : 0 ≤ muDens) (hpStar : pStar ∈ omegaP d_under rbar)
    (ha_bdd : ∀ s < n, ∀ᵐ ω ∂μ, ‖(P.value s ω).1‖ ≤ abar)
    (hdens : ∀ s < n, ∀ q ∈ omegaP d_under rbar,
      ∀ᵐ x ∂(μ.map (fun ω ↦ (P.value s ω).1)),
        |((condDistrib (fun ω ↦ (P.value s ω).2) (fun ω ↦ (P.value s ω).1) μ x)
            (Set.Ioi ⟪x, q⟫_ℝ)).toReal -
          ((condDistrib (fun ω ↦ (P.value s ω).2) (fun ω ↦ (P.value s ω).1) μ x)
            (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ≤ muDens * |⟪x, q - pStar⟫_ℝ|)
    {u₀ : ℕ} (epochPrice : (Fin u₀ → EuclideanSpace ℝ (Fin m) × ℝ) → EuclideanSpace ℝ (Fin m))
    (hMeas : Measurable epochPrice) (hMem : ∀ h, epochPrice h ∈ omegaP d_under rbar)
    (t : Fin n) (ht_ge : u₀ + T ≤ t.1)
    (hMatch : ∀ᵐ ω ∂μ, dualPolicyPrice (fun j : Fin n ↦ (P.value j.1 ω).1)
        (fun j : Fin n ↦ (P.value j.1 ω).2) d π t =
        epochPrice (fun j : Fin u₀ ↦ P.value j.1 ω)) :
    ∫ ω, (stageLagrangian d pStar (P.value t.1 ω).1 (P.value t.1 ω).2 pStar -
      stageLagrangian d pStar (P.value t.1 ω).1 (P.value t.1 ω).2
        (dualPolicyPrice (fun j : Fin n ↦ (P.value j.1 ω).1)
          (fun j : Fin n ↦ (P.value j.1 ω).2) d π t)) ∂μ ≤
      (muDens * abar ^ 2) * ∫ ω, ‖dualPolicyPrice (fun j : Fin n ↦ (P.value j.1 ω).1)
        (fun j : Fin n ↦ (P.value j.1 ω).2) d π t - pStar‖ ^ 2 ∂μ := by
  let K_k : Ω → ℕ := fun ω ↦ P.renewalCount u₀ ω + 1
  let U : Ω → (Fin u₀ → EuclideanSpace ℝ (Fin m) × ℝ) × ℕ :=
    fun ω ↦ (fun j : Fin u₀ ↦ P.value j.1 ω, P.arrivalTime (K_k ω) ω)
  let C : Ω → ℕ → ℕ × (ℕ → EuclideanSpace ℝ (Fin m) × ℝ) :=
    fun ω j ↦ (P.cycleLen j ω, P.cycleVal j ω)
  let V : Ω → ℕ → ℕ × (ℕ → EuclideanSpace ℝ (Fin m) × ℝ) := fun ω j ↦ C ω (K_k ω + j)
  have hK_m : Measurable K_k := (P.measurable_renewalCount u₀).add_const 1
  have hU_m : Measurable U :=
    (measurable_pi_iff.mpr fun j : Fin u₀ ↦ P.measurable_value j.1).prodMk
      (measurable_nat_index_rf P.measurable_arrivalTime hK_m)
  have hC_m (j : ℕ) : Measurable (fun ω ↦ C ω j) :=
    (P.measurable_cycleLen j).prodMk (P.measurable_cycleVal j)
  have hC_all : Measurable C := measurable_pi_iff.mpr hC_m
  have hV_m : Measurable V := measurable_pi_iff.mpr fun j ↦ measurable_nat_index_rf hC_m
    (hK_m.add_const j)
  have hpost := P.postCycle_indep u₀
  have hV_law : μ.map V = μ.map C := by
    have hVk_m (j : ℕ) : Measurable (fun ω ↦ C ω (K_k ω + j)) :=
      measurable_nat_index_rf hC_m (hK_m.add_const j)
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hVk_m).mp hpost.2.1,
      (iIndepFun_iff_map_fun_eq_infinitePi_map hC_m).mp P.iIndepFun_cycle]
    exact congrArg Measure.infinitePi (funext fun j ↦
      (hpost.2.2 j).map_eq.trans (P.identDistrib_cycle j).map_eq.symm)
  let H : ((Fin u₀ → EuclideanSpace ℝ (Fin m) × ℝ) × ℕ) ×
      (ℕ → ℕ × (ℕ → EuclideanSpace ℝ (Fin m) × ℝ)) → ℝ := fun z ↦
    let val := seqValue z.2 (t.1 - z.1.2)
    stageLagrangian d pStar val.1 val.2 pStar -
      stageLagrangian d pStar val.1 val.2 (epochPrice z.1.1)
  have hseq_m : Measurable (fun z : ((Fin u₀ → EuclideanSpace ℝ (Fin m) × ℝ) × ℕ) ×
      (ℕ → ℕ × (ℕ → EuclideanSpace ℝ (Fin m) × ℝ)) ↦ seqValue z.2 (t.1 - z.1.2)) :=
    measurable_nat_index_rf (fun Δ ↦ (measurable_seqValue Δ).comp measurable_snd)
      (measurable_const.sub (measurable_snd.comp measurable_fst))
  have hH_m : Measurable H := ((measurable_stageLagrangian d pStar pStar).comp hseq_m).sub
    ((measurable_stageLagrangian_unc d pStar).comp
      (hseq_m.prodMk (hMeas.comp (measurable_fst.comp measurable_fst))))
  have hT_le (ω : Ω) : P.arrivalTime (K_k ω) ω ≤ t.1 :=
    (P.lt_arrivalTime_renewalCount_succ_le u₀ ω).2.trans ht_ge
  have hU_supp : ∀ᵐ x ∂(μ.map U), x.2 ≤ t.1 :=
    (ae_map_iff hU_m.aemeasurable (measurableSet_le measurable_snd measurable_const)).mpr
      (Eventually.of_forall hT_le)
  have hV_supp : ∀ᵐ v ∂(μ.map V), ∀ Δ : Fin n, ‖(seqValue v Δ.1).1‖ ≤ abar := by
    rw [hV_law]; refine ae_all_iff.mpr fun Δ : Fin n ↦ (ae_map_iff hC_all.aemeasurable
      (measurableSet_le (continuous_norm.measurable.comp
        (measurable_fst.comp (measurable_seqValue Δ.1))) measurable_const)).mpr
      ((ha_bdd Δ.1 Δ.2).mono fun ω hω ↦ by
        dsimp only [C, Function.comp_apply]; rw [seqValue_orig_eq P Δ.1 ω]; exact hω)
  have hprod_int : Integrable H ((μ.map U).prod (μ.map V)) :=
    Integrable.of_bound hH_m.aestronglyMeasurable (abar * (2 * (rbar / d_under)))
      (((Measure.quasiMeasurePreserving_fst.ae hU_supp).and
        (Measure.quasiMeasurePreserving_snd.ae hV_supp)).mono fun z ⟨_, hz2⟩ ↦ by
          have hΔ : t.1 - z.1.2 < n := by omega
          dsimp only [H]; rw [Real.norm_of_nonneg (stageLagrangian_self_sub_nonneg _ _ _ _ _)]
          exact (stageLagrangian_self_sub_le_abs_inner _ _ _ _ _).trans
            ((abs_real_inner_le_norm _ _).trans (mul_le_mul (hz2 ⟨t.1 - z.1.2, hΔ⟩)
              (norm_sub_le_two_div (hMem _) hpStar) (norm_nonneg _) habar)))
  have h_inner_le : ∀ᵐ x ∂(μ.map U),
      ∫ v, H (x, v) ∂(μ.map V) ≤ muDens * abar ^ 2 * ‖epochPrice x.1 - pStar‖ ^ 2 := by
    filter_upwards [hU_supp] with x hx
    have h_eq_orig : ∫ v, H (x, v) ∂(μ.map V) = ∫ ω,
        (stageLagrangian d pStar (P.value (t.1 - x.2) ω).1 (P.value (t.1 - x.2) ω).2 pStar -
          stageLagrangian d pStar (P.value (t.1 - x.2) ω).1 (P.value (t.1 - x.2) ω).2
            (epochPrice x.1)) ∂μ := by
      rw [hV_law, integral_map hC_all.aemeasurable (show Measurable (fun v ↦ H (x, v)) from
        hH_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
        dsimp only [H]; rw [seqValue_orig_eq])
    rw [h_eq_orig, norm_sub_rev (epochPrice x.1) pStar]
    exact prop_R1_quad_upper d (epochPrice x.1) pStar
      (measurable_fst.comp (P.measurable_value _)).aemeasurable
      (measurable_snd.comp (P.measurable_value _)).aemeasurable
      hmuDens (ha_bdd _ (by omega)) (hdens _ (by omega) (epochPrice x.1) (hMem x.1))
  have h_norm_int : Integrable (fun x : (Fin u₀ → EuclideanSpace ℝ (Fin m) × ℝ) × ℕ ↦
      muDens * abar ^ 2 * ‖epochPrice x.1 - pStar‖ ^ 2) (μ.map U) :=
    Integrable.of_bound ((measurable_const.mul
      (((hMeas.comp measurable_fst).sub_const pStar).norm.pow_const 2))).aestronglyMeasurable
      (muDens * abar ^ 2 * (2 * (rbar / d_under)) ^ 2) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hmuDens (sq_nonneg _)) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
          (norm_sub_le_two_div (hMem _) hpStar) 2) (mul_nonneg hmuDens (sq_nonneg _)))
  have h_back : ∫ x, ‖epochPrice x.1 - pStar‖ ^ 2 ∂(μ.map U) =
      ∫ ω, ‖dualPolicyPrice (fun j : Fin n ↦ (P.value j.1 ω).1)
        (fun j : Fin n ↦ (P.value j.1 ω).2) d π t - pStar‖ ^ 2 ∂μ := by
    rw [integral_map hU_m.aemeasurable (show Measurable (fun x :
        (Fin u₀ → EuclideanSpace ℝ (Fin m) × ℝ) × ℕ ↦ ‖epochPrice x.1 - pStar‖ ^ 2) from
        ((hMeas.comp measurable_fst).sub_const pStar).norm.pow_const 2).aestronglyMeasurable]
    exact integral_congr_ae (hMatch.mono fun ω hmt ↦ by dsimp only [U]; rw [← hmt])
  calc ∫ ω, (stageLagrangian d pStar (P.value t.1 ω).1 (P.value t.1 ω).2 pStar -
        stageLagrangian d pStar (P.value t.1 ω).1 (P.value t.1 ω).2
          (dualPolicyPrice (fun j : Fin n ↦ (P.value j.1 ω).1)
            (fun j : Fin n ↦ (P.value j.1 ω).2) d π t)) ∂μ
      = ∫ ω, H (U ω, V ω) ∂μ := integral_congr_ae (hMatch.mono fun ω hmt ↦ by
          dsimp only [H, U, V]; rw [hmt, ← seqValue_postCycle_eq P u₀ t.1 ω (hT_le ω)])
    _ = ∫ x, (∫ v, H (x, v) ∂(μ.map V)) ∂(μ.map U) := by
        rw [← integral_map (hU_m.prodMk hV_m).aemeasurable hH_m.aestronglyMeasurable,
          (indepFun_iff_map_prod_eq_prod_map_map hU_m.aemeasurable hV_m.aemeasurable).mp hpost.1,
          integral_prod _ hprod_int]
    _ ≤ ∫ x, (muDens * abar ^ 2 * ‖epochPrice x.1 - pStar‖ ^ 2) ∂(μ.map U) :=
        integral_mono_ae hprod_int.integral_prod_left h_norm_int h_inner_le
    _ = (muDens * abar ^ 2) * ∫ ω, ‖dualPolicyPrice (fun j : Fin n ↦ (P.value j.1 ω).1)
          (fun j : Fin n ↦ (P.value j.1 ω).2) d π t - pStar‖ ^ 2 ∂μ := by
        rw [integral_const_mul, h_back]

theorem thm_R2_repaired_epoch_sharp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ}
    (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T)
    (d pStar : EuclideanSpace ℝ (Fin m)) (π : DualBasedPolicy m) {d_under rbar abar muDens : ℝ}
    (hd_pos : 0 < d_under) (hd : ∀ i, d_under ≤ d i) (hrbar : 0 ≤ rbar) (habar : 0 ≤ abar)
    (hmuDens : 0 ≤ muDens) (hpStar : pStar ∈ omegaP d_under rbar)
    (ha_bdd : ∀ s < n, ∀ᵐ ω ∂μ, ‖(P.value s ω).1‖ ≤ abar)
    (hr_bdd : ∀ s < n, ∀ᵐ ω ∂μ, |(P.value s ω).2| ≤ rbar)
    (hdens : ∀ s < n, ∀ q ∈ omegaP d_under rbar,
      ∀ᵐ x ∂(μ.map (fun ω ↦ (P.value s ω).1)),
        |((condDistrib (fun ω ↦ (P.value s ω).2) (fun ω ↦ (P.value s ω).1) μ x)
            (Set.Ioi ⟪x, q⟫_ℝ)).toReal -
          ((condDistrib (fun ω ↦ (P.value s ω).2) (fun ω ↦ (P.value s ω).1) μ x)
            (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ≤
          muDens * |⟪x, q - pStar⟫_ℝ|)
    (L : ℕ) (u : Fin L → ℕ) (epochIdx : Fin n → Fin L)
    (epochPrice : (k : Fin L) → (Fin (u k) → EuclideanSpace ℝ (Fin m) × ℝ) →
      EuclideanSpace ℝ (Fin m))
    (hu : ∀ t : Fin n, u (epochIdx t) ≤ t.1) (hMeas : ∀ k, Measurable (epochPrice k))
    (hMem : ∀ k h, epochPrice k h ∈ omegaP d_under rbar)
    (hMatch : ∀ t : Fin n, ∀ᵐ ω ∂μ,
      dualPolicyPrice (fun j : Fin n ↦ (P.value j.1 ω).1)
        (fun j : Fin n ↦ (P.value j.1 ω).2) d π t =
        epochPrice (epochIdx t) (fun j : Fin (u (epochIdx t)) ↦ P.value j.1 ω)) :
    regret P d π n ≤
      (muDens * abar ^ 2) * (∑ t : Fin n, ∫ ω, ‖dualPolicyPrice (fun j : Fin n ↦ (P.value j.1 ω).1)
        (fun j : Fin n ↦ (P.value j.1 ω).2) d π t - pStar‖ ^ 2 ∂μ) +
      (rbar + rbar * abar / d_under) * ∫ ω, ((n - depletionTime
        (fun j : Fin n ↦ (P.value j.1 ω).1) (fun j : Fin n ↦ (P.value j.1 ω).2)
        d π abar : ℕ) : ℝ) ∂μ +
      (rbar / d_under) * ∫ ω, ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i),
        dualPolicyLeftover (fun j : Fin n ↦ (P.value j.1 ω).1)
          (fun j : Fin n ↦ (P.value j.1 ω).2) d π n i ∂μ +
      (rbar + rbar * abar / d_under) * ((T : ℝ) * (L : ℝ)) := by
  have hae := (ae_all_iff.mpr fun t : Fin n ↦ ha_bdd t.1 t.2).and
    (ae_all_iff.mpr fun t : Fin n ↦ hr_bdd t.1 t.2)
  have hint_gap (t : Fin n) : Integrable (fun ω ↦
      stageLagrangian d pStar (P.value t.1 ω).1 (P.value t.1 ω).2 pStar -
        stageLagrangian d pStar (P.value t.1 ω).1 (P.value t.1 ω).2
          (dualPolicyPrice (fun j : Fin n ↦ (P.value j.1 ω).1)
            (fun j : Fin n ↦ (P.value j.1 ω).2) d π t)) μ :=
    Integrable.of_bound (((measurable_stageLagrangian d pStar pStar).comp
      (P.measurable_value t.1)).sub ((measurable_stageLagrangian_unc d pStar).comp
        (((measurable_fst.comp (P.measurable_value t.1)).prodMk
          (measurable_snd.comp (P.measurable_value t.1))).prodMk
          ((measurable_dualPolicyPrice d π t).comp
            (measurable_procPair P n))))).aestronglyMeasurable
      (abar * (2 * (rbar / d_under))) ((hae.and (hMatch t)).mono fun ω ⟨⟨haω, _⟩, hmt⟩ ↦ by
        rw [Real.norm_of_nonneg (stageLagrangian_self_sub_nonneg _ _ _ _ _)]
        exact (stageLagrangian_self_sub_le_abs_inner _ _ _ _ _).trans
          ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul (haω t) (hmt ▸ norm_sub_le_two_div (hMem _ _) hpStar)
              (norm_nonneg _) habar)))
  let transSet : Finset (Fin n) := Finset.univ.filter fun t : Fin n ↦ t.1 < u (epochIdx t) + T
  have htrans_card : transSet.card ≤ T * L := by
    have hsub : transSet ⊆ (Finset.univ : Finset (Fin L)).biUnion fun k ↦
        Finset.univ.filter fun t : Fin n ↦ epochIdx t = k ∧ t.1 < u k + T := fun t ht ↦
      mem_biUnion.mpr ⟨epochIdx t, mem_univ _,
        mem_filter.mpr ⟨mem_univ _, rfl, (mem_filter.mp ht).2⟩⟩
    have hcard_k (k : Fin L) :
        (Finset.univ.filter fun t : Fin n ↦ epochIdx t = k ∧ t.1 < u k + T).card ≤ T :=
      (Finset.card_le_card_of_injOn Fin.val (fun t ht ↦ Finset.mem_coe.mpr (mem_Ico.mpr
        ⟨(mem_filter.mp (Finset.mem_coe.mp ht)).2.1 ▸ hu t,
          (mem_filter.mp (Finset.mem_coe.mp ht)).2.2⟩)) (fun _ _ _ _ h ↦ Fin.ext h)).trans_eq
        (by simp)
    exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum fun k _ ↦ hcard_k k).trans_eq (by simp [mul_comm])))
  have hsum_all : ∑ t : Fin n, ∫ ω, (stageLagrangian d pStar (P.value t.1 ω).1 (P.value t.1 ω).2
        pStar - stageLagrangian d pStar (P.value t.1 ω).1 (P.value t.1 ω).2
          (dualPolicyPrice (fun j : Fin n ↦ (P.value j.1 ω).1)
            (fun j : Fin n ↦ (P.value j.1 ω).2) d π t)) ∂μ ≤
      (muDens * abar ^ 2) * (∑ t : Fin n, ∫ ω, ‖dualPolicyPrice
        (fun j : Fin n ↦ (P.value j.1 ω).1)
        (fun j : Fin n ↦ (P.value j.1 ω).2) d π t - pStar‖ ^ 2 ∂μ) +
        (rbar + rbar * abar / d_under) * ((T : ℝ) * (L : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin n ↦ t ∈ transSet)]
    have h1 : ∑ t ∈ Finset.univ.filter (· ∈ transSet),
          ∫ ω, (stageLagrangian d pStar (P.value t.1 ω).1 (P.value t.1 ω).2 pStar -
            stageLagrangian d pStar (P.value t.1 ω).1 (P.value t.1 ω).2
              (dualPolicyPrice (fun j : Fin n ↦ (P.value j.1 ω).1)
                (fun j : Fin n ↦ (P.value j.1 ω).2) d π t)) ∂μ ≤
        (rbar + rbar * abar / d_under) * ((T : ℝ) * (L : ℝ)) := by
      have hbd (t : Fin n) : ∫ ω, (stageLagrangian d pStar (P.value t.1 ω).1 (P.value t.1 ω).2
            pStar - stageLagrangian d pStar (P.value t.1 ω).1 (P.value t.1 ω).2
              (dualPolicyPrice (fun j : Fin n ↦ (P.value j.1 ω).1)
                (fun j : Fin n ↦ (P.value j.1 ω).2) d π t)) ∂μ ≤
          rbar + rbar * abar / d_under :=
        (integral_mono_ae (hint_gap t) (integrable_const (rbar + rbar * abar / d_under))
          (hae.mono fun ω ⟨haω, hrω⟩ ↦ by
            dsimp only
            rw [stageLagrangian_def d pStar (P.value t.1 ω).1 (P.value t.1 ω).2
              (dualPolicyPrice (fun j : Fin n ↦ (P.value j.1 ω).1)
                (fun j : Fin n ↦ (P.value j.1 ω).2) d π t)]
            exact stageLagrangian_sub_linear_le habar (haω t) (hrω t) hpStar
              (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))).trans_eq (by simp)
      refine (sum_le_sum fun t _ ↦ hbd t).trans ?_
      rw [sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter, Finset.univ_inter, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast htrans_card) (by positivity)
    have h2 : ∑ t ∈ Finset.univ.filter (· ∉ transSet),
          ∫ ω, (stageLagrangian d pStar (P.value t.1 ω).1 (P.value t.1 ω).2 pStar -
            stageLagrangian d pStar (P.value t.1 ω).1 (P.value t.1 ω).2
              (dualPolicyPrice (fun j : Fin n ↦ (P.value j.1 ω).1)
                (fun j : Fin n ↦ (P.value j.1 ω).2) d π t)) ∂μ ≤
        (muDens * abar ^ 2) * ∑ t : Fin n, ∫ ω, ‖dualPolicyPrice
          (fun j : Fin n ↦ (P.value j.1 ω).1)
          (fun j : Fin n ↦ (P.value j.1 ω).2) d π t - pStar‖ ^ 2 ∂μ :=
      (sum_le_sum fun t ht ↦ epoch_postCycle_bound P d pStar π habar hmuDens hpStar
        ha_bdd hdens (epochPrice (epochIdx t)) (hMeas _) (hMem _) t (by simpa [transSet] using
          (mem_filter.mp ht).2) (hMatch t)).trans (by
        rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
          (filter_subset _ _) fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (by positivity))
    rw [add_comm]; exact add_le_add h2 h1
  refine ((regret_expected_decomp P d pStar π hd_pos hd hrbar habar hpStar ha_bdd hr_bdd
    hint_gap).trans (add_le_add (add_le_add hsum_all le_rfl) le_rfl)).trans_eq (by ac_rfl)

private lemma cor_45_repaired_stopping_aux {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ}
    (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T)
    (d pStar : EuclideanSpace ℝ (Fin m)) (π : DualBasedPolicy m) {d_under rbar abar muDens : ℝ}
    (hd_pos : 0 < d_under) (hd : ∀ i, d_under ≤ d i) (hrbar : 0 ≤ rbar) (habar : 0 ≤ abar)
    (hmuDens : 0 ≤ muDens) (hpStar : pStar ∈ omegaP d_under rbar)
    (ha_bdd : ∀ s < n, ∀ᵐ ω ∂μ, ‖(P.value s ω).1‖ ≤ abar)
    (hr_bdd : ∀ s < n, ∀ᵐ ω ∂μ, |(P.value s ω).2| ≤ rbar)
    (hdens : ∀ s < n, ∀ q ∈ omegaP d_under rbar,
      ∀ᵐ x ∂(μ.map (fun ω ↦ (P.value s ω).1)),
        |((condDistrib (fun ω ↦ (P.value s ω).2) (fun ω ↦ (P.value s ω).1) μ x)
            (Set.Ioi ⟪x, q⟫_ℝ)).toReal -
          ((condDistrib (fun ω ↦ (P.value s ω).2) (fun ω ↦ (P.value s ω).1) μ x)
            (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ≤
          muDens * |⟪x, q - pStar⟫_ℝ|)
    (L : ℕ) (u : Fin L → ℕ) (epochIdx : Fin n → Fin L)
    (epochPrice : (k : Fin L) → (Fin (u k) → EuclideanSpace ℝ (Fin m) × ℝ) →
      EuclideanSpace ℝ (Fin m))
    (hu : ∀ t : Fin n, u (epochIdx t) ≤ t.1) (hMeas : ∀ k, Measurable (epochPrice k))
    (hMem : ∀ k h, epochPrice k h ∈ omegaP d_under rbar)
    (hMatch : ∀ t : Fin n, ∀ᵐ ω ∂μ,
      dualPolicyPrice (fun j : Fin n ↦ (P.value j.1 ω).1)
        (fun j : Fin n ↦ (P.value j.1 ω).2) d π t =
        epochPrice (epochIdx t) (fun j : Fin (u (epochIdx t)) ↦ P.value j.1 ω))
    (τ : Ω → ℕ) (hτ_meas : Measurable τ)
    (hτ_le : ∀ᵐ ω ∂μ, τ ω ≤ depletionTime
      (fun j : Fin n ↦ (P.value j.1 ω).1) (fun j : Fin n ↦ (P.value j.1 ω).2) d π abar) :
    let K := max (muDens * abar ^ 2)
      (max (rbar + rbar * abar / d_under + muDens * abar ^ 2 * (2 * (rbar / d_under)) ^ 2)
        (rbar / d_under))
    regret P d π n ≤ K *
      (∫ ω, (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t.1 < τ ω),
        ‖dualPolicyPrice (fun j : Fin n ↦ (P.value j.1 ω).1)
          (fun j : Fin n ↦ (P.value j.1 ω).2) d π t - pStar‖ ^ 2) ∂μ +
       ∫ ω, (((n - τ ω : ℕ) : ℝ) +
         ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i),
           dualPolicyLeftover (fun j : Fin n ↦ (P.value j.1 ω).1)
             (fun j : Fin n ↦ (P.value j.1 ω).2) d π n i) ∂μ +
       (T : ℝ) * (L : ℝ)) := by
  intro K
  let aF : Ω → Fin n → EuclideanSpace ℝ (Fin m) := fun ω j ↦ (P.value j.1 ω).1
  let rF : Ω → Fin n → ℝ := fun ω j ↦ (P.value j.1 ω).2
  have hz_m := measurable_procPair P n
  have hd0 : ∀ i, 0 < d i := fun i ↦ lt_of_lt_of_le hd_pos (hd i)
  have hsharp := thm_R2_repaired_epoch_sharp P d pStar π hd_pos hd hrbar habar hmuDens hpStar
    ha_bdd hr_bdd hdens L u epochIdx epochPrice hu hMeas hMem hMatch
  have hae_match := ae_all_iff.mpr hMatch
  have hint_p (t : Fin n) : Integrable (fun ω ↦ ‖dualPolicyPrice (aF ω) (rF ω) d π t - pStar‖ ^ 2)
      μ := Integrable.of_bound (((((measurable_dualPolicyPrice d π t).comp hz_m).sub_const
      pStar).norm).pow_const 2).aestronglyMeasurable ((2 * (rbar / d_under)) ^ 2)
    (hae_match.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hω t ▸ norm_sub_le_two_div (hMem _ _) hpStar) 2)
  have hint_head : Integrable (fun ω ↦ ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t.1 < τ ω),
      ‖dualPolicyPrice (aF ω) (rF ω) d π t - pStar‖ ^ 2) μ := by
    have hm : Measurable (fun ω ↦ ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t.1 < τ ω),
        ‖dualPolicyPrice (aF ω) (rF ω) d π t - pStar‖ ^ 2) := by
      simp_rw [Finset.sum_filter]
      exact Finset.measurable_sum Finset.univ fun t _ ↦ Measurable.ite
        (measurableSet_lt measurable_const hτ_meas)
        (((((measurable_dualPolicyPrice d π t).comp hz_m).sub_const pStar).norm).pow_const 2)
        measurable_const
    refine Integrable.of_bound hm.aestronglyMeasurable ((n : ℝ) * (2 * (rbar / d_under)) ^ 2)
      (hae_match.mono fun ω hω ↦ ?_)
    rw [Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _).trans
      ((sum_le_sum fun t _ ↦ pow_le_pow_left₀ (norm_nonneg _)
        (hω t ▸ norm_sub_le_two_div (hMem _ _) hpStar) 2).trans_eq (by simp [nsmul_eq_mul]))
  have hint_rem_dep := integrable_remTime_proc (μ := μ) n
    ((measurable_depletionTime d π abar).comp hz_m)
  have hint_rem_tau := integrable_remTime_proc (μ := μ) n hτ_meas
  have hint_b := integrable_leftoverSum_proc P d pStar π (fun i ↦ (hd0 i).le) habar ha_bdd
  have hsum_int : ∑ t : Fin n, ∫ ω, ‖dualPolicyPrice (aF ω) (rF ω) d π t - pStar‖ ^ 2 ∂μ ≤
      ∫ ω, (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t.1 < τ ω),
        ‖dualPolicyPrice (aF ω) (rF ω) d π t - pStar‖ ^ 2) ∂μ +
      (2 * (rbar / d_under)) ^ 2 * ∫ ω, ((n - τ ω : ℕ) : ℝ) ∂μ := by
    rw [← MeasureTheory.integral_finsetSum Finset.univ fun t _ ↦ hint_p t, ← integral_const_mul,
      ← integral_add hint_head (hint_rem_tau.const_mul _)]
    refine integral_mono_ae (integrable_finsetSum Finset.univ fun t _ ↦ hint_p t)
      (hint_head.add (hint_rem_tau.const_mul _)) ((hτ_le.and hae_match).mono fun ω ⟨_, hω⟩ ↦ ?_)
    dsimp only; rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin n ↦ t.1 < τ ω)]
    refine add_le_add le_rfl ((sum_le_sum fun t _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (hω t ▸ norm_sub_le_two_div (hMem _ _) hpStar) 2).trans_eq ?_)
    rw [sum_const, nsmul_eq_mul, card_filter_not_lt, mul_comm]
  have hrem_int := integral_mono_ae hint_rem_dep hint_rem_tau
    (hτ_le.mono fun ω hτω ↦ Nat.cast_le.mpr (Nat.sub_le_sub_left hτω n))
  dsimp only [Function.comp_def] at hint_rem_dep hrem_int
  have hK1 : muDens * abar ^ 2 ≤ K := le_max_left _ _
  have hK2 : rbar + rbar * abar / d_under + muDens * abar ^ 2 * (2 * (rbar / d_under)) ^ 2 ≤ K :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hK3 : rbar / d_under ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have htr_le : rbar + rbar * abar / d_under ≤ K :=
    (le_add_of_nonneg_right (by positivity)).trans hK2
  have hI1 : 0 ≤ ∫ ω, (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t.1 < τ ω),
      ‖dualPolicyPrice (aF ω) (rF ω) d π t - pStar‖ ^ 2) ∂μ :=
    integral_nonneg fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hI2 : 0 ≤ ∫ ω, ((n - τ ω : ℕ) : ℝ) ∂μ := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have hI3 : 0 ≤ ∫ ω, ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i),
      dualPolicyLeftover (aF ω) (rF ω) d π n i ∂μ :=
    integral_nonneg fun _ ↦ sum_nonneg fun i _ ↦
      dualPolicyLeftover_nonneg _ _ (fun j ↦ (hd0 j).le) _ _ _
  have hTL : 0 ≤ (T : ℝ) * (L : ℝ) := by positivity
  have hmu_nn : 0 ≤ muDens * abar ^ 2 := by positivity
  have hrem_int' : ∫ ω, ((n - depletionTime (aF ω) (rF ω) d π abar : ℕ) : ℝ) ∂μ ≤
      ∫ ω, ((n - τ ω : ℕ) : ℝ) ∂μ := hrem_int
  have hsharp' : regret P d π n ≤
      (muDens * abar ^ 2) *
        (∑ t : Fin n, ∫ ω, ‖dualPolicyPrice (aF ω) (rF ω) d π t - pStar‖ ^ 2 ∂μ) +
      (rbar + rbar * abar / d_under) *
        ∫ ω, ((n - depletionTime (aF ω) (rF ω) d π abar : ℕ) : ℝ) ∂μ +
      (rbar / d_under) * ∫ ω, ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i),
        dualPolicyLeftover (aF ω) (rF ω) d π n i ∂μ +
      (rbar + rbar * abar / d_under) * ((T : ℝ) * (L : ℝ)) := hsharp
  rw [integral_add hint_rem_tau hint_b]
  calc regret P d π n
      ≤ (muDens * abar ^ 2) * ((∫ ω, (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t.1 < τ ω),
            ‖dualPolicyPrice (aF ω) (rF ω) d π t - pStar‖ ^ 2) ∂μ) +
          (2 * (rbar / d_under)) ^ 2 * ∫ ω, ((n - τ ω : ℕ) : ℝ) ∂μ) +
        (rbar + rbar * abar / d_under) * ∫ ω, ((n - τ ω : ℕ) : ℝ) ∂μ +
        (rbar / d_under) * ∫ ω, ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i),
          dualPolicyLeftover (aF ω) (rF ω) d π n i ∂μ +
        (rbar + rbar * abar / d_under) * ((T : ℝ) * (L : ℝ)) :=
        hsharp'.trans (add_le_add (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left hsum_int hmu_nn)
          (mul_le_mul_of_nonneg_left hrem_int' (by positivity))) le_rfl) le_rfl)
    _ = (muDens * abar ^ 2) * (∫ ω, (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t.1 < τ ω),
            ‖dualPolicyPrice (aF ω) (rF ω) d π t - pStar‖ ^ 2) ∂μ) +
        (rbar + rbar * abar / d_under + muDens * abar ^ 2 * (2 * (rbar / d_under)) ^ 2) *
          ∫ ω, ((n - τ ω : ℕ) : ℝ) ∂μ +
        (rbar / d_under) * ∫ ω, ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i),
          dualPolicyLeftover (aF ω) (rF ω) d π n i ∂μ +
        (rbar + rbar * abar / d_under) * ((T : ℝ) * (L : ℝ)) := by ring
    _ ≤ K * (∫ ω, (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t.1 < τ ω),
            ‖dualPolicyPrice (aF ω) (rF ω) d π t - pStar‖ ^ 2) ∂μ) +
        K * ∫ ω, ((n - τ ω : ℕ) : ℝ) ∂μ +
        K * ∫ ω, ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i),
          dualPolicyLeftover (aF ω) (rF ω) d π n i ∂μ +
        K * ((T : ℝ) * (L : ℝ)) :=
        add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hK1 hI1)
          (mul_le_mul_of_nonneg_right hK2 hI2)) (mul_le_mul_of_nonneg_right hK3 hI3))
          (mul_le_mul_of_nonneg_right htr_le hTL)
    _ = K * (∫ ω, (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t.1 < τ ω),
            ‖dualPolicyPrice (aF ω) (rF ω) d π t - pStar‖ ^ 2) ∂μ +
          (∫ ω, ((n - τ ω : ℕ) : ℝ) ∂μ +
            ∫ ω, ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i),
              dualPolicyLeftover (aF ω) (rF ω) d π n i ∂μ) +
          (T : ℝ) * (L : ℝ)) := by ring

/-- **Repaired Theorem R2 (epoch-partitioned policies)**: for any deterministic epoch assignment
`t ↦ epochIdx t` with start `u (epochIdx t) ≤ t` on which `p_t` is
`(P.value 0, ..., P.value (u k - 1))`-measurable and lies in `omegaP d_under rbar`, expected regret
satisfies
`Δ_n(π) ≤ K * (E[∑_{t < τ_ā} ‖p_t - p*‖^2] + E[(n - τ_ā) + ∑_{i ∈ I_B} b_{n, i}] + T * L)`.
-/
theorem thm_R2_repaired_epoch {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ}
    (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T)
    (d pStar : EuclideanSpace ℝ (Fin m)) (π : DualBasedPolicy m) {d_under rbar abar muDens : ℝ}
    (hd_pos : 0 < d_under) (hd : ∀ i, d_under ≤ d i) (hrbar : 0 ≤ rbar) (habar : 0 ≤ abar)
    (hmuDens : 0 ≤ muDens) (hpStar : pStar ∈ omegaP d_under rbar)
    (ha_bdd : ∀ s < n, ∀ᵐ ω ∂μ, ‖(P.value s ω).1‖ ≤ abar)
    (hr_bdd : ∀ s < n, ∀ᵐ ω ∂μ, |(P.value s ω).2| ≤ rbar)
    (hdens : ∀ s < n, ∀ q ∈ omegaP d_under rbar,
      ∀ᵐ x ∂(μ.map (fun ω ↦ (P.value s ω).1)),
        |((condDistrib (fun ω ↦ (P.value s ω).2) (fun ω ↦ (P.value s ω).1) μ x)
            (Set.Ioi ⟪x, q⟫_ℝ)).toReal -
          ((condDistrib (fun ω ↦ (P.value s ω).2) (fun ω ↦ (P.value s ω).1) μ x)
            (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ≤
          muDens * |⟪x, q - pStar⟫_ℝ|)
    (L : ℕ) (u : Fin L → ℕ) (epochIdx : Fin n → Fin L)
    (epochPrice : (k : Fin L) → (Fin (u k) → EuclideanSpace ℝ (Fin m) × ℝ) →
      EuclideanSpace ℝ (Fin m))
    (hu : ∀ t : Fin n, u (epochIdx t) ≤ t.1) (hMeas : ∀ k, Measurable (epochPrice k))
    (hMem : ∀ k h, epochPrice k h ∈ omegaP d_under rbar)
    (hMatch : ∀ t : Fin n, ∀ᵐ ω ∂μ,
      dualPolicyPrice (fun j : Fin n ↦ (P.value j.1 ω).1)
        (fun j : Fin n ↦ (P.value j.1 ω).2) d π t =
        epochPrice (epochIdx t) (fun j : Fin (u (epochIdx t)) ↦ P.value j.1 ω)) :
    let K := max (muDens * abar ^ 2)
      (max (rbar + rbar * abar / d_under + muDens * abar ^ 2 * (2 * (rbar / d_under)) ^ 2)
        (rbar / d_under))
    regret P d π n ≤ K *
      (∫ ω, (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦
          t.1 < depletionTime (fun j : Fin n ↦ (P.value j.1 ω).1)
            (fun j : Fin n ↦ (P.value j.1 ω).2) d π abar),
        ‖dualPolicyPrice (fun j : Fin n ↦ (P.value j.1 ω).1)
          (fun j : Fin n ↦ (P.value j.1 ω).2) d π t - pStar‖ ^ 2) ∂μ +
       ∫ ω, (((n - depletionTime (fun j : Fin n ↦ (P.value j.1 ω).1)
         (fun j : Fin n ↦ (P.value j.1 ω).2) d π abar : ℕ) : ℝ) +
         ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i),
           dualPolicyLeftover (fun j : Fin n ↦ (P.value j.1 ω).1)
             (fun j : Fin n ↦ (P.value j.1 ω).2) d π n i) ∂μ +
       (T : ℝ) * (L : ℝ)) :=
  cor_45_repaired_stopping_aux P d pStar π hd_pos hd hrbar habar hmuDens hpStar
    ha_bdd hr_bdd hdens L u epochIdx epochPrice hu hMeas hMem hMatch
    (fun ω ↦ depletionTime (fun j : Fin n ↦ (P.value j.1 ω).1)
      (fun j : Fin n ↦ (P.value j.1 ω).2) d π abar)
    ((measurable_depletionTime d π abar).comp (measurable_procPair P n))
    (Eventually.of_forall fun _ ↦ le_rfl)

/-- **Repaired Corollary 4.5 (stopping-time version)**: for any measurable `τ ≤ τ_ā` a.s.,
expected regret is bounded with `∑_{t < τ} ‖p_t - p*‖^2 + (n - τ) + ∑_{i ∈ I_B} b_{n, i} + T L`.
-/
theorem cor_45_repaired_stopping {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ}
    (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T)
    (d pStar : EuclideanSpace ℝ (Fin m)) (π : DualBasedPolicy m) {d_under rbar abar muDens : ℝ}
    (hd_pos : 0 < d_under) (hd : ∀ i, d_under ≤ d i) (hrbar : 0 ≤ rbar) (habar : 0 ≤ abar)
    (hmuDens : 0 ≤ muDens) (hpStar : pStar ∈ omegaP d_under rbar)
    (ha_bdd : ∀ s < n, ∀ᵐ ω ∂μ, ‖(P.value s ω).1‖ ≤ abar)
    (hr_bdd : ∀ s < n, ∀ᵐ ω ∂μ, |(P.value s ω).2| ≤ rbar)
    (hdens : ∀ s < n, ∀ q ∈ omegaP d_under rbar,
      ∀ᵐ x ∂(μ.map (fun ω ↦ (P.value s ω).1)),
        |((condDistrib (fun ω ↦ (P.value s ω).2) (fun ω ↦ (P.value s ω).1) μ x)
            (Set.Ioi ⟪x, q⟫_ℝ)).toReal -
          ((condDistrib (fun ω ↦ (P.value s ω).2) (fun ω ↦ (P.value s ω).1) μ x)
            (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ≤
          muDens * |⟪x, q - pStar⟫_ℝ|)
    (L : ℕ) (u : Fin L → ℕ) (epochIdx : Fin n → Fin L)
    (epochPrice : (k : Fin L) → (Fin (u k) → EuclideanSpace ℝ (Fin m) × ℝ) →
      EuclideanSpace ℝ (Fin m))
    (hu : ∀ t : Fin n, u (epochIdx t) ≤ t.1) (hMeas : ∀ k, Measurable (epochPrice k))
    (hMem : ∀ k h, epochPrice k h ∈ omegaP d_under rbar)
    (hMatch : ∀ t : Fin n, ∀ᵐ ω ∂μ,
      dualPolicyPrice (fun j : Fin n ↦ (P.value j.1 ω).1)
        (fun j : Fin n ↦ (P.value j.1 ω).2) d π t =
        epochPrice (epochIdx t) (fun j : Fin (u (epochIdx t)) ↦ P.value j.1 ω))
    (τ : Ω → ℕ) (hτ_meas : Measurable τ)
    (hτ_le : ∀ᵐ ω ∂μ, τ ω ≤ depletionTime
      (fun j : Fin n ↦ (P.value j.1 ω).1) (fun j : Fin n ↦ (P.value j.1 ω).2) d π abar) :
    let K := max (muDens * abar ^ 2)
      (max (rbar + rbar * abar / d_under + muDens * abar ^ 2 * (2 * (rbar / d_under)) ^ 2)
        (rbar / d_under))
    regret P d π n ≤ K *
      (∫ ω, (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t.1 < τ ω),
        ‖dualPolicyPrice (fun j : Fin n ↦ (P.value j.1 ω).1)
          (fun j : Fin n ↦ (P.value j.1 ω).2) d π t - pStar‖ ^ 2) ∂μ +
       ∫ ω, (((n - τ ω : ℕ) : ℝ) +
         ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ 0 < pStar i),
           dualPolicyLeftover (fun j : Fin n ↦ (P.value j.1 ω).1)
             (fun j : Fin n ↦ (P.value j.1 ω).2) d π n i) ∂μ +
       (T : ℝ) * (L : ℝ)) :=
  cor_45_repaired_stopping_aux P d pStar π hd_pos hd hrbar habar hmuDens hpStar
    ha_bdd hr_bdd hdens L u epochIdx epochPrice hu hMeas hMem hMatch τ hτ_meas hτ_le

end RegretBounds

end Papers.arxiv_2209_08657

end
end

