module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongdong Liu, Bin Li, Zizhan Zheng, Y.
   Thomas Hou, Bo Ji, "Towards Optimal Tradeoff Between Data Freshness and Update Cost in
   Information-update Systems", arXiv:2204.14123 (v2), https://arxiv.org/abs/2204.14123, DOI:
   https://doi.org/10.1109/JIOT.2023.3234872. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_14123.AverageCostBellman
import Mathlib.Tactic

/-!
# Average-Cost MDP Optimality Over Online Policies

This module formalizes the average-cost Bellman verification and Theorem 1
(`thm:exi_opt_avg_mdp`, Eq. (22)) over online policies $\Pi$ and randomized online policies under
$\mathrm{Bernoulli}(\lambda)$ arrivals ($\lambda \in (0, 1]$) from Section V of
`arXiv:2204.14123v2`. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_14123.bernoulliExpectedTotalCost_ge_of_avgBellman`: Bellman lower bound
  $N g^* + \mathbb{E}[h(s_1)] \le \mathbb{E}[C^\pi(N)] + \mathbb{E}[h(s_{N+1})]$ for any
  online capped reactive policy $\pi \in \Pi^{R+}$.
* `Papers.arxiv_2204_14123.hasBernoulliLongTermAvgCost_optimal_extendedThreshold`: optimality of
  `extendedThresholdPolicy (avgOptThreshold ...)` achieving `avgOptGain` over all online policies.
* `Papers.arxiv_2204_14123.exists_optimal_extended_threshold_policy`,
  `Papers.arxiv_2204_14123.thm_exi_opt_avg_mdp_randomized`,
  `Papers.arxiv_2204_14123.exists_optimal_threshold_policy_of_p_le_f`,
  `Papers.arxiv_2204_14123.exists_optimal_threshold_policy_of_pos_of_p_le_f`: Theorem 1
  (`thm:exi_opt_avg_mdp`), establishing existence of an optimal (extended or finite) threshold
  policy over deterministic and randomized online policies.

## Source correspondence

* Section V (`sec:monotone_optimal_policies`), Theorem 1 (`thm:exi_opt_avg_mdp`, Eq. (22)):
  `bernoulliExpectedTotalCost_ge_of_avgBellman`,
  `hasBernoulliLongTermAvgCost_optimal_extendedThreshold`,
  `exists_optimal_extended_threshold_policy`,
  `thm_exi_opt_avg_mdp_randomized`,
  `exists_optimal_threshold_policy_of_p_le_f`,
  `exists_optimal_threshold_policy_of_pos_of_p_le_f`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_14123

open BoundedContinuousFunction MeasureTheory ProbabilityTheory Filter
open scoped BigOperators

/-! ### Section V: Bellman Lower Bound & Optimality Over Online Policies -/

/-- AoI growth over `k` consecutive slots without an update after slot `t`. -/
theorem aoi_add_eq_of_no_update {u : ℕ → Bool} {t k : ℕ}
    (h : ∀ m, 1 ≤ m → m ≤ k → u (t + m) = false) :
    aoi u (t + k) = aoi u t + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : ∀ m, 1 ≤ m → m ≤ k → u (t + m) = false :=
      fun m hm1 hmk ↦ h m hm1 (Nat.le_succ_of_le hmk)
    have h2 : u (t + (k + 1)) = false := h (k + 1) (Nat.succ_pos k) le_rfl
    rw [← add_assoc, aoi_succ, add_assoc, h2]
    simp only [Bool.false_eq_true, ↓reduceIte, ih h1]
    omega

private theorem preAoi_reactive_succ {req : RequestStream} {u : ℕ → Bool}
    (hreact : IsReactiveSchedule req u) {j : ℕ} (hj : 1 ≤ j) (k : ℕ)
    (hr : req.r (j + 1) = req.r j + k + 1) :
    preAoi u (req.r (j + 1)) = (if u (req.r j) then 0 else preAoi u (req.r j)) + k + 1 := by
  have hno : ∀ m, 1 ≤ m → m ≤ k → u (req.r j + m) = false := by
    intro m hm1 hmk
    by_contra hu
    have hut : u (req.r j + m) = true := Bool.eq_true_of_not_eq_false hu
    obtain ⟨i, _, hi⟩ := hreact.arrival (by omega : 1 ≤ req.r j + m) hut
    have hlt1 : req.r j < req.r i := by omega
    have hlt2 : req.r i < req.r (j + 1) := by omega
    rw [req.r_lt_iff] at hlt1 hlt2
    omega
  have haoi_add := aoi_add_eq_of_no_update hno
  have hrpos : 1 ≤ req.r j := req.one_le_r hj
  obtain ⟨t₀, ht₀⟩ := Nat.exists_eq_add_of_le' hrpos
  have haoi_rj : aoi u (req.r j) = if u (req.r j) then 0 else preAoi u (req.r j) := by
    rw [ht₀, aoi_succ, preAoi_succ, ← ht₀]
  rw [hr, preAoi_succ, haoi_add, haoi_rj]

private theorem preAoi_online_geometric_congr {π : Policy} (hπ : IsOnlinePolicy π)
    {ξ₁ ξ₂ : ℕ → ℕ} {j : ℕ} (h : ∀ i < j + 1, ξ₁ i = ξ₂ i) :
    preAoi (π (geometricInterarrivalStream ξ₁)) ((geometricInterarrivalStream ξ₁).r (j + 1)) =
      preAoi (π (geometricInterarrivalStream ξ₂)) ((geometricInterarrivalStream ξ₂).r (j + 1)) ∧
    π (geometricInterarrivalStream ξ₁) ((geometricInterarrivalStream ξ₁).r (j + 1)) =
      π (geometricInterarrivalStream ξ₂) ((geometricInterarrivalStream ξ₂).r (j + 1)) := by
  have hr : (geometricInterarrivalStream ξ₁).r (j + 1) =
      (geometricInterarrivalStream ξ₂).r (j + 1) := by
    simp only [geometricInterarrivalStream_r]
    exact interarrivalTime_congr h
  have hrpos : 1 ≤ (geometricInterarrivalStream ξ₁).r (j + 1) :=
    (geometricInterarrivalStream ξ₁).one_le_r (Nat.succ_pos j)
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' hrpos
  have hpre :
      preAoi (π (geometricInterarrivalStream ξ₁)) (t + 1) =
        preAoi (π (geometricInterarrivalStream ξ₂)) (t + 1) := by
    apply preAoi_congr
    intro s hs
    exact isOnlinePolicy_geometric_congr hπ h (by rw [← geometricInterarrivalStream_r, ht]; omega)
  have hact :
      π (geometricInterarrivalStream ξ₁) ((geometricInterarrivalStream ξ₁).r (j + 1)) =
        π (geometricInterarrivalStream ξ₂) ((geometricInterarrivalStream ξ₂).r (j + 1)) := by
    rw [← hr]
    exact isOnlinePolicy_geometric_congr hπ h (by rw [geometricInterarrivalStream_r])
  exact ⟨by rw [← hr, ht, hpre], hact⟩

private def padPrefix (n : ℕ) (u : Fin n → ℕ) : ℕ → ℕ :=
  fun i ↦ if hi : i < n then u ⟨i, hi⟩ else 0

private theorem padPrefix_eq {n : ℕ} (u : Fin n → ℕ) {i : ℕ} (hi : i < n) :
    padPrefix n u i = u ⟨i, hi⟩ :=
  dite_eq_left hi

private theorem integrable_stepCost_of_isOnline_isCappedReactive
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {f : ℕ → ℝ} (hf_nn : ∀ d, 0 ≤ f d) {p : ℝ} (hp : 0 ≤ p)
    {π : Policy} (hπ_on : IsOnlinePolicy π) (hπ_cap : IsCappedReactivePolicy f p π) (j : ℕ) :
    Integrable
      (fun ξ ↦
        let req := geometricInterarrivalStream ξ
        let u := π req
        if u (req.r (j + 1)) then p else f (preAoi u (req.r (j + 1))))
      (bernoulliArrivalMeasure lam h0 h1) := by
  let gC : (Fin (j + 1) → ℕ) → ℝ := fun u ↦
    let req := geometricInterarrivalStream (padPrefix (j + 1) u)
    let sched := π req
    if sched (req.r (j + 1)) then p else f (preAoi sched (req.r (j + 1)))
  have hmeas : Measurable (fun ξ : ℕ → ℕ ↦
      let req := geometricInterarrivalStream ξ
      let u := π req
      if u (req.r (j + 1)) then p else f (preAoi u (req.r (j + 1)))) := by
    have heq : (fun ξ : ℕ → ℕ ↦
        let req := geometricInterarrivalStream ξ
        let u := π req
        if u (req.r (j + 1)) then p else f (preAoi u (req.r (j + 1)))) =
        gC ∘ (fun ξ (i : Fin (j + 1)) ↦ ξ i.1) := by
      funext ξ
      have hSA := preAoi_online_geometric_congr hπ_on
        (fun i hi ↦ (padPrefix_eq (fun k : Fin (j + 1) ↦ ξ k.1) hi).symm)
      dsimp [gC]
      rw [← hSA.1, ← hSA.2]
    rw [heq]
    exact Measurable.of_discrete.comp (measurable_pi_iff.2 (fun i ↦ measurable_pi_apply i.1))
  refine Integrable.of_bound hmeas.aestronglyMeasurable p (Filter.Eventually.of_forall (fun ξ ↦ ?_))
  have hle := requestCost_le_p_of_isCappedReactiveSchedule
    (hπ_cap.schedule (geometricInterarrivalStream ξ)) (Nat.succ_pos j)
  have hnn : 0 ≤ if π (geometricInterarrivalStream ξ) ((geometricInterarrivalStream ξ).r (j + 1))
      then p else f (preAoi (π (geometricInterarrivalStream ξ))
        ((geometricInterarrivalStream ξ).r (j + 1))) := by
    split_ifs
    · exact hp
    · exact hf_nn _
  rw [Real.norm_of_nonneg hnn]
  exact hle

private theorem measurable_prefix_proj (j : ℕ) {α : Type*} [MeasurableSpace α]
    (g : (Fin (j + 1) → ℕ) → α) :
    Measurable (fun ξ : ℕ → ℕ ↦ g (fun i : Fin (j + 1) ↦ ξ i.1)) :=
  Measurable.of_discrete.comp (measurable_pi_iff.2 (fun i ↦ measurable_pi_apply i.1))

private theorem online_step_branch_congr {π : Policy} (hπ_on : IsOnlinePolicy π) (j : ℕ)
    (ξ : ℕ → ℕ) {α : Type*} (g : ℕ → α) :
    let ξu := padPrefix (j + 1) (fun i : Fin (j + 1) ↦ ξ i.1)
    let S : (ℕ → ℕ) → ℕ := fun ζ ↦
      preAoi (π (geometricInterarrivalStream ζ)) ((geometricInterarrivalStream ζ).r (j + 1))
    let A : (ℕ → ℕ) → Bool := fun ζ ↦
      π (geometricInterarrivalStream ζ) ((geometricInterarrivalStream ζ).r (j + 1))
    g (if A ξu then 0 else S ξu) = g (if A ξ then 0 else S ξ) := by
  dsimp only
  let ξu := padPrefix (j + 1) (fun i : Fin (j + 1) ↦ ξ i.1)
  have hSA := preAoi_online_geometric_congr hπ_on
    (fun i hi ↦ (padPrefix_eq (fun k : Fin (j + 1) ↦ ξ k.1) hi).symm)
  by_cases hA : π (geometricInterarrivalStream ξ) ((geometricInterarrivalStream ξ).r (j + 1)) = true
  · have hAu :
        π (geometricInterarrivalStream ξu) ((geometricInterarrivalStream ξu).r (j + 1)) = true :=
      hSA.2.symm.trans hA
    simp only [ξu, hA, hAu, ↓reduceIte]
  · have hAf :
        π (geometricInterarrivalStream ξ) ((geometricInterarrivalStream ξ).r (j + 1)) = false :=
      Bool.eq_false_iff.2 hA
    have hAu :
        π (geometricInterarrivalStream ξu) ((geometricInterarrivalStream ξu).r (j + 1)) = false :=
      hSA.2.symm.trans hAf
    simp only [ξu, hSA.1, hAf, hAu, Bool.false_eq_true, ↓reduceIte]

private theorem one_step_expect_bellman_integrals
    {f : ℕ → ℝ} {p lam gStar : ℝ} {h : ℕ → ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hpos : ∀ s, 1 ≤ s → h s ∈ Set.Icc 0 p)
    {π : Policy} (hπ_on : IsOnlinePolicy π) (hπ_react : IsReactivePolicy π) (j : ℕ)
    (hint_cost : Integrable
      (fun ξ ↦
        let req := geometricInterarrivalStream ξ
        let u := π req
        if u (req.r (j + 1)) then p else f (preAoi u (req.r (j + 1))))
      (bernoulliArrivalMeasure lam h0.le h1)) :
    Integrable
      (fun ξ ↦
        gStar +
          h (preAoi (π (geometricInterarrivalStream ξ))
            ((geometricInterarrivalStream ξ).r (j + 1))))
      (bernoulliArrivalMeasure lam h0.le h1) ∧
    Integrable
      (fun ξ ↦
        let req := geometricInterarrivalStream ξ
        let u := π req
        let s := preAoi u (req.r (j + 1))
        (if u (req.r (j + 1)) then p else f s) +
          (if u (req.r (j + 1)) then ∑' k : ℕ, (1 - lam) ^ k * lam * h (k + 1)
           else ∑' k : ℕ, (1 - lam) ^ k * lam * h (s + k + 1)))
      (bernoulliArrivalMeasure lam h0.le h1) ∧
    (∫ ξ,
        (gStar +
          h (preAoi (π (geometricInterarrivalStream ξ))
            ((geometricInterarrivalStream ξ).r (j + 1))))
        ∂(bernoulliArrivalMeasure lam h0.le h1) =
      gStar +
        ∫ ξ, h (preAoi (π (geometricInterarrivalStream ξ))
            ((geometricInterarrivalStream ξ).r (j + 1)))
          ∂(bernoulliArrivalMeasure lam h0.le h1)) ∧
    (∫ ξ,
        (let req := geometricInterarrivalStream ξ
         let u := π req
         let s := preAoi u (req.r (j + 1))
         (if u (req.r (j + 1)) then p else f s) +
           (if u (req.r (j + 1)) then ∑' k : ℕ, (1 - lam) ^ k * lam * h (k + 1)
            else ∑' k : ℕ, (1 - lam) ^ k * lam * h (s + k + 1)))
        ∂(bernoulliArrivalMeasure lam h0.le h1) =
      (∫ ξ,
          (let req := geometricInterarrivalStream ξ
           let u := π req
           if u (req.r (j + 1)) then p else f (preAoi u (req.r (j + 1))))
          ∂(bernoulliArrivalMeasure lam h0.le h1)) +
        ∫ ξ, h (preAoi (π (geometricInterarrivalStream ξ))
            ((geometricInterarrivalStream ξ).r (j + 2)))
          ∂(bernoulliArrivalMeasure lam h0.le h1)) := by
  let P := bernoulliArrivalMeasure lam h0.le h1
  let S : (ℕ → ℕ) → ℕ := fun ξ ↦
    preAoi (π (geometricInterarrivalStream ξ)) ((geometricInterarrivalStream ξ).r (j + 1))
  let A : (ℕ → ℕ) → Bool := fun ξ ↦
    π (geometricInterarrivalStream ξ) ((geometricInterarrivalStream ξ).r (j + 1))
  let F : (Fin (j + 1) → ℕ) → ℕ → ℝ := fun u k ↦
    let ξu := padPrefix (j + 1) u
    h ((if A ξu then 0 else S ξu) + k + 1)
  have hp_nn : 0 ≤ p := (hpos 1 le_rfl).1.trans (hpos 1 le_rfl).2
  have hF_bdd : ∃ C : ℝ, ∀ u k, |F u k| ≤ C := by
    refine ⟨p, fun u k ↦ ?_⟩
    have hmem := hpos ((if A (padPrefix (j + 1) u) then 0 else S (padPrefix (j + 1) u)) + k + 1)
      (by omega)
    exact abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
  have hnext_eq : ∀ ξ,
      h (preAoi (π (geometricInterarrivalStream ξ)) ((geometricInterarrivalStream ξ).r (j + 2))) =
        F (fun i : Fin (j + 1) ↦ ξ i.1) (ξ (j + 1)) := by
    intro ξ
    have hr : (geometricInterarrivalStream ξ).r (j + 2) =
        (geometricInterarrivalStream ξ).r (j + 1) + ξ (j + 1) + 1 := by
      simp [geometricInterarrivalStream_r, interarrivalTime_succ]
    have hpre := preAoi_reactive_succ (hπ_react.schedule (geometricInterarrivalStream ξ))
      (Nat.succ_pos j) (ξ (j + 1)) hr
    simp only [Nat.succ_eq_add_one] at hpre
    change h (preAoi (π (geometricInterarrivalStream ξ))
        ((geometricInterarrivalStream ξ).r (j + 1 + 1))) = _
    rw [hpre]
    exact (online_step_branch_congr hπ_on j ξ (fun z ↦ h (z + ξ (j + 1) + 1))).symm
  have htsum_eq : ∀ ξ,
      (∑' k : ℕ, (1 - lam) ^ k * lam * F (fun i : Fin (j + 1) ↦ ξ i.1) k) =
        if A ξ then ∑' k : ℕ, (1 - lam) ^ k * lam * h (k + 1)
        else ∑' k : ℕ, (1 - lam) ^ k * lam * h (S ξ + k + 1) := by
    intro ξ
    have hbr := online_step_branch_congr hπ_on j ξ
      (fun z ↦ ∑' k : ℕ, (1 - lam) ^ k * lam * h (z + k + 1))
    dsimp only [F]
    rw [hbr]
    dsimp only [S, A]
    split_ifs <;> simp only [zero_add]
  have hint_next :
      ∫ ξ, h (preAoi (π (geometricInterarrivalStream ξ))
          ((geometricInterarrivalStream ξ).r (j + 2))) ∂P =
        ∫ ξ, (if A ξ then ∑' k : ℕ, (1 - lam) ^ k * lam * h (k + 1)
              else ∑' k : ℕ, (1 - lam) ^ k * lam * h (S ξ + k + 1)) ∂P := by
    simp_rw [hnext_eq, ← htsum_eq]
    exact integral_prefix_succ_bernoulliArrivalMeasure h0 h1 (j + 1) F hF_bdd
  have hint_S : Integrable (fun ξ ↦ h (S ξ)) P := by
    have heq : (fun ξ : ℕ → ℕ ↦ h (S ξ)) =
        (fun u : Fin (j + 1) → ℕ ↦ h (S (padPrefix (j + 1) u))) ∘
          (fun ξ (i : Fin (j + 1)) ↦ ξ i.1) := by
      funext ξ
      have hSA := preAoi_online_geometric_congr hπ_on
        (fun i hi ↦ (padPrefix_eq (fun k : Fin (j + 1) ↦ ξ k.1) hi).symm)
      exact congrArg h hSA.1
    have hm : Measurable (fun ξ : ℕ → ℕ ↦ h (S ξ)) := by
      rw [heq]
      exact measurable_prefix_proj j (fun u : Fin (j + 1) → ℕ ↦ h (S (padPrefix (j + 1) u)))
    refine Integrable.of_bound hm.aestronglyMeasurable p (Filter.Eventually.of_forall ?_)
    intro ξ
    have hmem := hpos (S ξ) (one_le_preAoi_r _ _ (Nat.succ_pos j))
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
  have hint_T : Integrable (fun ξ ↦
      if A ξ then ∑' k : ℕ, (1 - lam) ^ k * lam * h (k + 1)
      else ∑' k : ℕ, (1 - lam) ^ k * lam * h (S ξ + k + 1)) P := by
    have heq : (fun ξ : ℕ → ℕ ↦
        if A ξ then ∑' k : ℕ, (1 - lam) ^ k * lam * h (k + 1)
        else ∑' k : ℕ, (1 - lam) ^ k * lam * h (S ξ + k + 1)) =
        (fun u : Fin (j + 1) → ℕ ↦ ∑' k : ℕ, (1 - lam) ^ k * lam * F u k) ∘
          (fun ξ (i : Fin (j + 1)) ↦ ξ i.1) :=
      funext (fun ξ ↦ (htsum_eq ξ).symm)
    let h' : ℕ → ℝ := fun z ↦ if 1 ≤ z then h z else 0
    have hh'bdd : ∀ z, |h' z| ≤ p := fun z ↦ by
      dsimp [h']
      split_ifs with hz
      · have hmem := hpos z hz
        exact abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
      · simpa using hp_nn
    let hBdd := bddOfBound h' p hh'bdd
    have hnorm : ‖hBdd‖ ≤ p := (BoundedContinuousFunction.norm_le hp_nn).2 (fun z ↦ by
      simpa [hBdd, Real.norm_eq_abs] using hh'bdd z)
    have hm : Measurable (fun ξ : ℕ → ℕ ↦
        if A ξ then ∑' k : ℕ, (1 - lam) ^ k * lam * h (k + 1)
        else ∑' k : ℕ, (1 - lam) ^ k * lam * h (S ξ + k + 1)) := by
      rw [heq]
      exact measurable_prefix_proj j
        (fun u : Fin (j + 1) → ℕ ↦ ∑' k : ℕ, (1 - lam) ^ k * lam * F u k)
    refine Integrable.of_bound hm.aestronglyMeasurable p (Filter.Eventually.of_forall ?_)
    intro ξ
    rw [Real.norm_eq_abs]
    split_ifs
    · have heq1 : (∑' k : ℕ, (1 - lam) ^ k * lam * h (k + 1)) =
          ∑' k : ℕ, (1 - lam) ^ k * lam * hBdd (k + 1) :=
        tsum_congr (fun k ↦ by simp [hBdd, h'])
      rw [heq1]
      exact (abs_tsum_geomWeight_mul_le h0 h1 hBdd (fun k ↦ k + 1)).trans hnorm
    · have heq2 : (∑' k : ℕ, (1 - lam) ^ k * lam * h (S ξ + k + 1)) =
          ∑' k : ℕ, (1 - lam) ^ k * lam * hBdd (S ξ + k + 1) :=
        tsum_congr (fun k ↦ by simp [hBdd, h'])
      rw [heq2]
      exact (abs_tsum_geomWeight_mul_le h0 h1 hBdd (fun k ↦ S ξ + k + 1)).trans hnorm
  refine ⟨(integrable_const gStar).add hint_S, hint_cost.add hint_T, ?_, ?_⟩
  · rw [integral_add (integrable_const gStar) hint_S, integral_const, probReal_univ, one_smul]
  · rw [integral_add hint_cost hint_T, ← hint_next]

private theorem one_step_expect_of_avgBellman
    {f : ℕ → ℝ} {p lam gStar : ℝ} {h : ℕ → ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hpos : ∀ s, 1 ≤ s → h s ∈ Set.Icc 0 p)
    {π : Policy} (hπ_on : IsOnlinePolicy π) (hπ_react : IsReactivePolicy π) (j : ℕ)
    (hstep_ineq : ∀ ξ,
      let req := geometricInterarrivalStream ξ
      let u := π req
      let s := preAoi u (req.r (j + 1))
      gStar + h s ≤
        (if u (req.r (j + 1)) then p else f s) +
          (if u (req.r (j + 1)) then ∑' k : ℕ, (1 - lam) ^ k * lam * h (k + 1)
           else ∑' k : ℕ, (1 - lam) ^ k * lam * h (s + k + 1)))
    (hint_cost : Integrable
      (fun ξ ↦
        let req := geometricInterarrivalStream ξ
        let u := π req
        if u (req.r (j + 1)) then p else f (preAoi u (req.r (j + 1))))
      (bernoulliArrivalMeasure lam h0.le h1)) :
    gStar +
        ∫ ξ, h (preAoi (π (geometricInterarrivalStream ξ))
            ((geometricInterarrivalStream ξ).r (j + 1)))
          ∂(bernoulliArrivalMeasure lam h0.le h1) ≤
      (∫ ξ,
          (let req := geometricInterarrivalStream ξ
           let u := π req
           if u (req.r (j + 1)) then p else f (preAoi u (req.r (j + 1))))
          ∂(bernoulliArrivalMeasure lam h0.le h1)) +
        ∫ ξ, h (preAoi (π (geometricInterarrivalStream ξ))
            ((geometricInterarrivalStream ξ).r (j + 2)))
          ∂(bernoulliArrivalMeasure lam h0.le h1) := by
  obtain ⟨hint_lhs, hint_rhs, heq_lhs, heq_rhs⟩ :=
    one_step_expect_bellman_integrals (gStar := gStar) h0 h1 hpos hπ_on hπ_react j hint_cost
  rw [← heq_lhs, ← heq_rhs]
  exact integral_mono hint_lhs hint_rhs hstep_ineq

private theorem one_step_expect_le_of_avgBellman
    {f : ℕ → ℝ} {p lam gStar : ℝ} {h : ℕ → ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hpos : ∀ s, 1 ≤ s → h s ∈ Set.Icc 0 p)
    {π : Policy} (hπ_on : IsOnlinePolicy π) (hπ_react : IsReactivePolicy π) (j : ℕ)
    (hstep_ineq : ∀ ξ,
      let req := geometricInterarrivalStream ξ
      let u := π req
      let s := preAoi u (req.r (j + 1))
      (if u (req.r (j + 1)) then p else f s) +
        (if u (req.r (j + 1)) then ∑' k : ℕ, (1 - lam) ^ k * lam * h (k + 1)
         else ∑' k : ℕ, (1 - lam) ^ k * lam * h (s + k + 1)) ≤
        gStar + h s)
    (hint_cost : Integrable
      (fun ξ ↦
        let req := geometricInterarrivalStream ξ
        let u := π req
        if u (req.r (j + 1)) then p else f (preAoi u (req.r (j + 1))))
      (bernoulliArrivalMeasure lam h0.le h1)) :
    (∫ ξ,
        (let req := geometricInterarrivalStream ξ
         let u := π req
         if u (req.r (j + 1)) then p else f (preAoi u (req.r (j + 1))))
        ∂(bernoulliArrivalMeasure lam h0.le h1)) +
      ∫ ξ, h (preAoi (π (geometricInterarrivalStream ξ))
          ((geometricInterarrivalStream ξ).r (j + 2)))
        ∂(bernoulliArrivalMeasure lam h0.le h1) ≤
      gStar +
        ∫ ξ, h (preAoi (π (geometricInterarrivalStream ξ))
            ((geometricInterarrivalStream ξ).r (j + 1)))
          ∂(bernoulliArrivalMeasure lam h0.le h1) := by
  obtain ⟨hint_lhs, hint_rhs, heq_lhs, heq_rhs⟩ :=
    one_step_expect_bellman_integrals (gStar := gStar) h0 h1 hpos hπ_on hπ_react j hint_cost
  rw [← heq_lhs, ← heq_rhs]
  exact integral_mono hint_rhs hint_lhs hstep_ineq

private theorem bernoulliExpectedTotalCost_succ_of_isOnline_isCappedReactive
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {f : ℕ → ℝ} (hf0 : f 0 = 0) (hf_nn : ∀ d, 0 ≤ f d) {p : ℝ} (hp : 0 ≤ p)
    {π : Policy} (hπ_on : IsOnlinePolicy π) (hπ_cap : IsCappedReactivePolicy f p π) (N : ℕ) :
    bernoulliExpectedTotalCost lam h0 h1 f p π (N + 1) =
      bernoulliExpectedTotalCost lam h0 h1 f p π N +
        ∫ ξ, (let req := geometricInterarrivalStream ξ
              let u := π req
              if u (req.r (N + 1)) then p else f (preAoi u (req.r (N + 1))))
          ∂(bernoulliArrivalMeasure lam h0 h1) := by
  have hintN := integrable_totalCost_of_isOnline_isCappedReactive lam h0 h1 hf0 hf_nn hp
    hπ_on hπ_cap N
  have hint_step := integrable_stepCost_of_isOnline_isCappedReactive h0 h1 hf_nn hp hπ_on
    hπ_cap N
  have hpoint : ∀ ξ,
      totalCost f p (π (geometricInterarrivalStream ξ)) (geometricInterarrivalStream ξ) (N + 1) =
        totalCost f p (π (geometricInterarrivalStream ξ)) (geometricInterarrivalStream ξ) N +
          (let req := geometricInterarrivalStream ξ
           let u := π req
           if u (req.r (N + 1)) then p else f (preAoi u (req.r (N + 1)))) := by
    intro ξ
    let req := geometricInterarrivalStream ξ
    let u := π req
    rw [totalCost_eq_sum_requests_of_isReactiveSchedule hf0 p
        (hπ_cap.isReactivePolicy.schedule _) (N + 1),
      totalCost_eq_sum_requests_of_isReactiveSchedule hf0 p
        (hπ_cap.isReactivePolicy.schedule _) N]
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), add_comm]
  simp_rw [bernoulliExpectedTotalCost_def, hpoint]
  exact integral_add hintN hint_step

/-- Bellman lower bound over any online capped reactive policy `π`:
$N g^* + \mathbb{E}[h(s_1)] \le \mathbb{E}[C^\pi(N)] + \mathbb{E}[h(s_{N+1})]$, where
$s_j = \mathrm{preAoi}(\pi(r), r_j)$. -/
theorem bernoulliExpectedTotalCost_ge_of_avgBellman
    {f : ℕ → ℝ} {p lam gStar : ℝ} {h : ℕ → ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hf0 : f 0 = 0) (hf_mono : Monotone f) (hp : 0 ≤ p)
    (hpos : ∀ s, 1 ≤ s → h s ∈ Set.Icc 0 p) (hbell : AvgBellmanEq f p lam gStar h)
    {π : Policy} (hπ_on : IsOnlinePolicy π) (hπ_cap : IsCappedReactivePolicy f p π) (N : ℕ) :
    (N : ℝ) * gStar +
        ∫ ξ, h (preAoi (π (geometricInterarrivalStream ξ))
            ((geometricInterarrivalStream ξ).r 1))
          ∂(bernoulliArrivalMeasure lam h0.le h1) ≤
      bernoulliExpectedTotalCost lam h0.le h1 f p π N +
        ∫ ξ, h (preAoi (π (geometricInterarrivalStream ξ))
            ((geometricInterarrivalStream ξ).r (N + 1)))
          ∂(bernoulliArrivalMeasure lam h0.le h1) := by
  have hf_nn : ∀ d, 0 ≤ f d := fun d ↦ hf0 ▸ hf_mono (Nat.zero_le d)
  induction N with
  | zero => simp [bernoulliExpectedTotalCost_def]
  | succ N ih =>
    have hcost_succ := bernoulliExpectedTotalCost_succ_of_isOnline_isCappedReactive h0.le h1 hf0
      hf_nn hp hπ_on hπ_cap N
    have hstep := one_step_expect_of_avgBellman (gStar := gStar) h0 h1 hpos hπ_on
      hπ_cap.isReactivePolicy N
      (fun ξ ↦ by
        let req := geometricInterarrivalStream ξ
        let u := π req
        have hadm : isAdmissibleAction f p (preAoi u (req.r (N + 1))) (u (req.r (N + 1))) := by
          rw [isAdmissibleAction_iff]
          by_cases hu : u (req.r (N + 1)) = true
          · exact Or.inl hu
          · right
            by_contra hnot
            exact hu ((hπ_cap.schedule req).update_of_le (Nat.succ_pos N) (le_of_not_gt hnot))
        have hle := avgBellmanEq_le_of_admissible hbell (preAoi u (req.r (N + 1))) hadm
        dsimp only [req, u] at hle ⊢
        cases hact :
            π (geometricInterarrivalStream ξ) ((geometricInterarrivalStream ξ).r (N + 1))
        · simp only [hact, epochCost_false, Bool.false_eq_true, ↓reduceIte] at hle ⊢
          exact hle
        · simp only [hact, epochCost_true, ↓reduceIte] at hle ⊢
          exact hle)
      (integrable_stepCost_of_isOnline_isCappedReactive h0.le h1 hf_nn hp hπ_on hπ_cap N)
    rw [hcost_succ, Nat.cast_add, Nat.cast_one]
    linarith

private theorem bernoulliExpectedTotalCost_le_of_avgBellman_greedy
    {f : ℕ → ℝ} {p lam gStar : ℝ} {h : ℕ → ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hf0 : f 0 = 0) (hf_mono : Monotone f) (hp : 0 ≤ p)
    (hbdd : ∀ s, |h s| ≤ p) (hpos : ∀ s, 1 ≤ s → h s ∈ Set.Icc 0 p) (hmono : Monotone h)
    (hbell : AvgBellmanEq f p lam gStar h) (N : ℕ) :
    let π := extendedThresholdPolicy (avgOptThreshold f p lam h)
    bernoulliExpectedTotalCost lam h0.le h1 f p π N +
        ∫ ξ, h (preAoi (π (geometricInterarrivalStream ξ))
            ((geometricInterarrivalStream ξ).r (N + 1)))
          ∂(bernoulliArrivalMeasure lam h0.le h1) ≤
      (N : ℝ) * gStar +
        ∫ ξ, h (preAoi (π (geometricInterarrivalStream ξ))
            ((geometricInterarrivalStream ξ).r 1))
          ∂(bernoulliArrivalMeasure lam h0.le h1) := by
  have hf_nn : ∀ d, 0 ≤ f d := fun d ↦ hf0 ▸ hf_mono (Nat.zero_le d)
  let π := extendedThresholdPolicy (avgOptThreshold f p lam h)
  have hπ_on := isOnlinePolicy_extendedThresholdPolicy (avgOptThreshold f p lam h)
  have hπ_react := isReactivePolicy_extendedThresholdPolicy (avgOptThreshold f p lam h)
  have hπ_cap := isCappedReactivePolicy_extendedThreshold_avgOptThreshold h0 h1 hf0 hf_mono hp
    ⟨p, hbdd⟩ hmono
  have hgreedy : ∀ (req : RequestStream) {j : ℕ}, 1 ≤ j →
      π req (req.r j) = avgGreedyAction f p lam h (preAoi (π req) (req.r j)) := by
    intro req j hj
    have hpre := one_le_preAoi_r (π req) req hj
    rw [avgGreedyAction_eq_extendedThreshold h0 h1 hf_mono ⟨p, hbdd⟩ hmono hpre]
    cases hopt : avgOptThreshold f p lam h with
    | none => simp only [π, hopt, extendedThresholdPolicy_apply, extendedThresholdSchedule_none]
    | some tau =>
      simp only [π, hopt, extendedThresholdPolicy_apply, extendedThresholdSchedule_some]
      exact thresholdSchedule_r req hj
  induction N with
  | zero => simp [bernoulliExpectedTotalCost_def]
  | succ N ih =>
    have hcost_succ := bernoulliExpectedTotalCost_succ_of_isOnline_isCappedReactive h0.le h1 hf0
      hf_nn hp hπ_on hπ_cap N
    have hstep_eq : ∀ ξ,
        let req := geometricInterarrivalStream ξ
        let u := π req
        let s := preAoi u (req.r (N + 1))
        gStar + h s =
          (if u (req.r (N + 1)) then p else f s) +
            (if u (req.r (N + 1)) then ∑' k : ℕ, (1 - lam) ^ k * lam * h (k + 1)
             else ∑' k : ℕ, (1 - lam) ^ k * lam * h (s + k + 1)) := by
      intro ξ
      dsimp only
      have hact := hgreedy (geometricInterarrivalStream ξ) (Nat.succ_pos N)
      have heq := avgBellmanEq_eq_avgGreedyAction hbell
        (preAoi (π (geometricInterarrivalStream ξ)) ((geometricInterarrivalStream ξ).r (N + 1)))
      rw [← hact] at heq
      rw [heq]
      cases π (geometricInterarrivalStream ξ) ((geometricInterarrivalStream ξ).r (N + 1)) <;> simp
    have hstep := one_step_expect_le_of_avgBellman h0 h1 hpos hπ_on hπ_react N
      (fun ξ ↦ (hstep_eq ξ).symm.le)
      (integrable_stepCost_of_isOnline_isCappedReactive h0.le h1 hf_nn hp hπ_on hπ_cap N)
    dsimp only [π] at ih ⊢
    rw [hcost_succ, Nat.cast_add, Nat.cast_one]
    linarith

private theorem integral_h_preAoi_r_mem_Icc
    {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) {p : ℝ} {h : ℕ → ℝ}
    (hpos : ∀ s, 1 ≤ s → h s ∈ Set.Icc 0 p)
    {π : Policy} (hπ_on : IsOnlinePolicy π) {j : ℕ} (hj : 1 ≤ j) :
    ∫ ξ, h (preAoi (π (geometricInterarrivalStream ξ)) ((geometricInterarrivalStream ξ).r j))
      ∂(bernoulliArrivalMeasure lam h0.le h1) ∈ Set.Icc 0 p := by
  let P := bernoulliArrivalMeasure lam h0.le h1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have heq : (fun ξ : ℕ → ℕ ↦
      h (preAoi (π (geometricInterarrivalStream ξ)) ((geometricInterarrivalStream ξ).r (m + 1)))) =
      (fun u : Fin (m + 1) → ℕ ↦
        let ξu := padPrefix (m + 1) u
        h (preAoi (π (geometricInterarrivalStream ξu))
          ((geometricInterarrivalStream ξu).r (m + 1)))) ∘
        (fun ξ (i : Fin (m + 1)) ↦ ξ i.1) := by
    funext ξ
    have hSA := preAoi_online_geometric_congr hπ_on
      (fun i hi ↦ (padPrefix_eq (fun k : Fin (m + 1) ↦ ξ k.1) hi).symm)
    exact congrArg h hSA.1
  have hm : Measurable (fun ξ : ℕ → ℕ ↦
      h (preAoi (π (geometricInterarrivalStream ξ))
        ((geometricInterarrivalStream ξ).r (m + 1)))) := by
    rw [heq]
    exact measurable_prefix_proj m (fun u : Fin (m + 1) → ℕ ↦
      let ξu := padPrefix (m + 1) u
      h (preAoi (π (geometricInterarrivalStream ξu))
        ((geometricInterarrivalStream ξu).r (m + 1))))
  have hint : Integrable (fun ξ : ℕ → ℕ ↦
      h (preAoi (π (geometricInterarrivalStream ξ))
        ((geometricInterarrivalStream ξ).r (m + 1)))) P := by
    refine Integrable.of_bound hm.aestronglyMeasurable p (Filter.Eventually.of_forall ?_)
    intro ξ
    have hp_nn : 0 ≤ p := (hpos 1 le_rfl).1.trans (hpos 1 le_rfl).2
    have hmem := hpos _ (one_le_preAoi_r (π (geometricInterarrivalStream ξ))
      (geometricInterarrivalStream ξ) (by omega : 1 ≤ m + 1))
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hmem.1, hp_nn], hmem.2⟩
  refine ⟨integral_nonneg (fun ξ ↦ (hpos _ (one_le_preAoi_r (π (geometricInterarrivalStream ξ))
      (geometricInterarrivalStream ξ) (by omega : 1 ≤ m + 1))).1), ?_⟩
  exact (integral_mono hint (integrable_const p) (fun ξ ↦
    (hpos _ (one_le_preAoi_r (π (geometricInterarrivalStream ξ))
      (geometricInterarrivalStream ξ) (by omega : 1 ≤ m + 1))).2)).trans (by simp [probReal_univ])

private theorem avgOptGain_sub_div_le_bernoulliExpectedAvgCostN
    {f : ℕ → ℝ} {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hf0 : f 0 = 0) (hf_mono : Monotone f) (hp : 0 ≤ p)
    {π : Policy} (hπ_on : IsOnlinePolicy π) (hπ_cap : IsCappedReactivePolicy f p π)
    {N : ℕ} (hN : 1 ≤ N) :
    avgOptGain f p lam h0 h1 hf0 hf_mono hp - p / (N : ℝ) ≤
      bernoulliExpectedAvgCostN lam h0.le h1 f p π N := by
  let gStar := avgOptGain f p lam h0 h1 hf0 hf_mono hp
  have hpos : ∀ s, 1 ≤ s → avgRelValue f p lam h0 h1 hf0 hf_mono hp s ∈ Set.Icc 0 p :=
    fun s hs ↦ avgRelValue_mem_Icc f p lam h0 h1 hf0 hf_mono hp hs
  have hge := bernoulliExpectedTotalCost_ge_of_avgBellman h0 h1 hf0 hf_mono hp hpos
    (avgBellmanEq_avgOptGain_avgRelValue f p lam h0 h1 hf0 hf_mono hp) hπ_on hπ_cap N
  have h1m := integral_h_preAoi_r_mem_Icc h0 h1 hpos hπ_on le_rfl
  have hNm := integral_h_preAoi_r_mem_Icc h0 h1 hpos hπ_on (by omega : 1 ≤ N + 1)
  have htot : (N : ℝ) * gStar - p ≤ bernoulliExpectedTotalCost lam h0.le h1 f p π N := by
    linarith [h1m.1, hNm.2]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [bernoulliExpectedAvgCostN_def]
  calc
    gStar - p / (N : ℝ) = ((N : ℝ) * gStar - p) / (N : ℝ) := by
      rw [sub_div, mul_div_cancel_left₀ gStar hNpos.ne']
    _ ≤ bernoulliExpectedTotalCost lam h0.le h1 f p π N / (N : ℝ) :=
      div_le_div_of_nonneg_right htot hNpos.le

/-- Optimality of `extendedThresholdPolicy (avgOptThreshold ...)` achieving `avgOptGain` over
all online policies `Π` under `Bernoulli(lam)` arrivals. -/
theorem hasBernoulliLongTermAvgCost_optimal_extendedThreshold
    (f : ℕ → ℝ) (p lam : ℝ) (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hf0 : f 0 = 0) (hf_mono : Monotone f) (hp : 0 ≤ p) :
    let gStar := avgOptGain f p lam h0 h1 hf0 hf_mono hp
    let h := avgRelValue f p lam h0 h1 hf0 hf_mono hp
    let πStar := extendedThresholdPolicy (avgOptThreshold f p lam h)
    IsOnlinePolicy πStar ∧
    IsCappedReactivePolicy f p πStar ∧
    HasBernoulliLongTermAvgCost lam h0.le h1 f p πStar gStar ∧
    ∀ (π : Policy) (c : ℝ),
      IsOnlinePolicy π →
      HasBernoulliLongTermAvgCost lam h0.le h1 f p π c →
      gStar ≤ c := by
  have hf_nn : ∀ d, 0 ≤ f d := fun d ↦ hf0 ▸ hf_mono (Nat.zero_le d)
  let gStar := avgOptGain f p lam h0 h1 hf0 hf_mono hp
  let h := avgRelValue f p lam h0 h1 hf0 hf_mono hp
  let πStar := extendedThresholdPolicy (avgOptThreshold f p lam h)
  have hbdd := abs_avgRelValue_le_p f p lam h0 h1 hf0 hf_mono hp
  have hpos : ∀ s, 1 ≤ s → h s ∈ Set.Icc 0 p :=
    fun s hs ↦ avgRelValue_mem_Icc f p lam h0 h1 hf0 hf_mono hp hs
  have hmono := avgRelValue_monotone f p lam h0 h1 hf0 hf_mono hp
  have hbell := avgBellmanEq_avgOptGain_avgRelValue f p lam h0 h1 hf0 hf_mono hp
  have hπ_on := isOnlinePolicy_extendedThresholdPolicy (avgOptThreshold f p lam h)
  have hπ_cap := isCappedReactivePolicy_extendedThreshold_avgOptThreshold h0 h1 hf0 hf_mono hp
    ⟨p, hbdd⟩ hmono
  have hdiv0 : Tendsto (fun N : ℕ ↦ p / (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlo : Tendsto (fun N : ℕ ↦ gStar - p / (N : ℝ)) atTop (nhds gStar) := by
    simpa using tendsto_const_nhds.sub hdiv0
  have hhi : Tendsto (fun N : ℕ ↦ gStar + p / (N : ℝ)) atTop (nhds gStar) := by
    simpa using tendsto_const_nhds.add hdiv0
  refine ⟨hπ_on, hπ_cap, ?_, ?_⟩
  · rw [hasBernoulliLongTermAvgCost_iff]
    refine ⟨fun N ↦ integrable_totalCost_of_isOnline_isCappedReactive lam h0.le h1 hf0 hf_nn hp
        hπ_on hπ_cap N, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
      (Filter.eventually_atTop.2 ⟨1, fun N hN ↦
        avgOptGain_sub_div_le_bernoulliExpectedAvgCostN h0 h1 hf0 hf_mono hp hπ_on hπ_cap hN⟩)
      (Filter.eventually_atTop.2 ⟨1, fun N hN ↦ ?_⟩)
    have hle := bernoulliExpectedTotalCost_le_of_avgBellman_greedy h0 h1 hf0 hf_mono hp
      hbdd hpos hmono hbell N
    have h1m := integral_h_preAoi_r_mem_Icc h0 h1 hpos hπ_on le_rfl
    have hNm := integral_h_preAoi_r_mem_Icc h0 h1 hpos hπ_on (by omega : 1 ≤ N + 1)
    have htot : bernoulliExpectedTotalCost lam h0.le h1 f p πStar N ≤ (N : ℝ) * gStar + p := by
      linarith [h1m.2, hNm.1]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [bernoulliExpectedAvgCostN_def]
    calc
      bernoulliExpectedTotalCost lam h0.le h1 f p πStar N / (N : ℝ)
          ≤ ((N : ℝ) * gStar + p) / (N : ℝ) := div_le_div_of_nonneg_right htot hNpos.le
      _ = gStar + p / (N : ℝ) := by rw [add_div, mul_div_cancel_left₀ gStar hNpos.ne']
  · intro π c hπ hc
    rw [hasBernoulliLongTermAvgCost_iff] at hc
    obtain ⟨π', hπ'_on, hπ'_cap, hπ'_cost, _, _⟩ :=
      online_capped_reactive_policy_sufficient.{0} hf0 hf_mono hp hπ
    refine le_of_tendsto_of_tendsto hlo hc.2 (Filter.eventually_atTop.2 ⟨1, fun N hN ↦ ?_⟩)
    exact (avgOptGain_sub_div_le_bernoulliExpectedAvgCostN h0 h1 hf0 hf_mono hp
        hπ'_on hπ'_cap hN).trans
      (bernoulliExpectedAvgCostN_le_of_pointwise lam h0.le h1 N
        (integrable_totalCost_of_isOnline_isCappedReactive lam h0.le h1 hf0 hf_nn hp
          hπ'_on hπ'_cap N)
        (hc.1 N) (fun req ↦ hπ'_cost req N))

/-- **Theorem 1 (`thm:exi_opt_avg_mdp`, extended-threshold form)**: existence of an optimal
extended threshold `tauStar : Option ℕ` minimizing long-term average expected cost over `Π`. -/
theorem exists_optimal_extended_threshold_policy
    (f : ℕ → ℝ) (p lam : ℝ) (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hf0 : f 0 = 0) (hf_mono : Monotone f) (hp : 0 ≤ p) :
    ∃ (tauStar : Option ℕ) (gStar : ℝ),
      (∀ k, tauStar = some k → 1 ≤ k) ∧
      IsOnlinePolicy (extendedThresholdPolicy tauStar) ∧
      IsReactivePolicy (extendedThresholdPolicy tauStar) ∧
      IsCappedReactivePolicy f p (extendedThresholdPolicy tauStar) ∧
      HasBernoulliLongTermAvgCost lam h0.le h1 f p (extendedThresholdPolicy tauStar) gStar ∧
      ∀ (π : Policy) (c : ℝ),
        IsOnlinePolicy π →
        HasBernoulliLongTermAvgCost lam h0.le h1 f p π c →
        gStar ≤ c := by
  let h := avgRelValue f p lam h0 h1 hf0 hf_mono hp
  obtain ⟨hon, hcap, hcost, hopt⟩ :=
    hasBernoulliLongTermAvgCost_optimal_extendedThreshold f p lam h0 h1 hf0 hf_mono hp
  exact ⟨avgOptThreshold f p lam h, avgOptGain f p lam h0 h1 hf0 hf_mono hp,
    fun _ hk ↦ avgOptThreshold_pos f p lam h hk, hon, hcap.isReactivePolicy, hcap, hcost, hopt⟩

/-- Optimality of the deterministic threshold policy among all randomized online policies
`π : Ω → Policy` on any probability space `(Ω, μ)`. -/
theorem thm_exi_opt_avg_mdp_randomized
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : ℕ → ℝ} {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hf0 : f 0 = 0) (hf_mono : Monotone f) (hp : 0 ≤ p)
    {π : Ω → Policy} (hπ : ∀ ω, IsOnlinePolicy (π ω))
    (hint_inner : ∀ N ω, Integrable
      (fun ξ ↦ totalCost f p (π ω (geometricInterarrivalStream ξ))
        (geometricInterarrivalStream ξ) N)
      (bernoulliArrivalMeasure lam h0.le h1))
    (hint_outer : ∀ N, Integrable
      (fun ω ↦ bernoulliExpectedAvgCostN lam h0.le h1 f p (π ω) N) μ)
    {c : ℝ}
    (hc : Tendsto (fun N ↦ ∫ ω, bernoulliExpectedAvgCostN lam h0.le h1 f p (π ω) N ∂μ)
      atTop (nhds c)) :
    avgOptGain f p lam h0 h1 hf0 hf_mono hp ≤ c := by
  have hf_nn : ∀ d, 0 ≤ f d := fun d ↦ hf0 ▸ hf_mono (Nat.zero_le d)
  let gStar := avgOptGain f p lam h0 h1 hf0 hf_mono hp
  have hlo : Tendsto (fun N : ℕ ↦ gStar - p / (N : ℝ)) atTop (nhds gStar) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine le_of_tendsto_of_tendsto hlo hc (Filter.eventually_atTop.2 ⟨1, fun N hN ↦ ?_⟩)
  have hpt : ∀ ω, gStar - p / (N : ℝ) ≤ bernoulliExpectedAvgCostN lam h0.le h1 f p (π ω) N := by
    intro ω
    obtain ⟨π', hπ'_on, hπ'_cap, hπ'_cost, _, _⟩ :=
      online_capped_reactive_policy_sufficient.{0} hf0 hf_mono hp (hπ ω)
    exact (avgOptGain_sub_div_le_bernoulliExpectedAvgCostN h0 h1 hf0 hf_mono hp
        hπ'_on hπ'_cap hN).trans
      (bernoulliExpectedAvgCostN_le_of_pointwise lam h0.le h1 N
        (integrable_totalCost_of_isOnline_isCappedReactive lam h0.le h1 hf0 hf_nn hp
          hπ'_on hπ'_cap N)
        (hint_inner N ω) (fun req ↦ hπ'_cost req N))
  simpa [integral_const, probReal_univ] using
    integral_mono (integrable_const (gStar - p / (N : ℝ))) (hint_outer N) hpt

/-- **Theorem 1 (`thm:exi_opt_avg_mdp`, finite threshold when $\sup_\Delta f(\Delta) \ge p$)**:
existence of a finite optimal threshold `tauStar ≥ 1` (`tauStar ≤
  max 1 (deltaStar f p h_reach)`). -/
theorem exists_optimal_threshold_policy_of_p_le_f
    (f : ℕ → ℝ) (p lam : ℝ) (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hf0 : f 0 = 0) (hf_mono : Monotone f) (hp : 0 ≤ p)
    (h_reach : ∃ d : ℕ, p ≤ f d) :
    ∃ (tauStar : ℕ) (gStar : ℝ),
      1 ≤ tauStar ∧
      tauStar ≤ max 1 (deltaStar f p h_reach) ∧
      IsOnlinePolicy (thresholdPolicy tauStar) ∧
      IsReactivePolicy (thresholdPolicy tauStar) ∧
      IsCappedReactivePolicy f p (thresholdPolicy tauStar) ∧
      IsThresholdPolicy tauStar (thresholdPolicy tauStar) ∧
      HasBernoulliLongTermAvgCost lam h0.le h1 f p (thresholdPolicy tauStar) gStar ∧
      ∀ (π : Policy) (c : ℝ),
        IsOnlinePolicy π →
        HasBernoulliLongTermAvgCost lam h0.le h1 f p π c →
        gStar ≤ c := by
  let h := avgRelValue f p lam h0 h1 hf0 hf_mono hp
  obtain ⟨tauStar, hopt_eq, htau1, htau_le⟩ := avgOptThreshold_eq_some_of_p_le_f h0 h1 hf_mono
    ⟨p, abs_avgRelValue_le_p f p lam h0 h1 hf0 hf_mono hp⟩
    (avgRelValue_monotone f p lam h0 h1 hf0 hf_mono hp) h_reach
  obtain ⟨hon, hcap, hcost, hopt⟩ :=
    hasBernoulliLongTermAvgCost_optimal_extendedThreshold f p lam h0 h1 hf0 hf_mono hp
  have hpol : extendedThresholdPolicy (avgOptThreshold f p lam h) = thresholdPolicy tauStar := by
    funext req
    rw [hopt_eq, extendedThresholdPolicy_apply, extendedThresholdSchedule_some,
      thresholdPolicy_apply]
  rw [hpol] at hon hcap hcost
  exact ⟨tauStar, avgOptGain f p lam h0 h1 hf0 hf_mono hp, htau1, htau_le, hon,
    isReactivePolicy_thresholdPolicy tauStar, hcap,
    isThresholdPolicy_thresholdPolicy tauStar, hcost, hopt⟩

/-- Strict-update-cost (`0 < p`) specialization giving `tauStar ≤ deltaStar f p h_reach`. -/
theorem exists_optimal_threshold_policy_of_pos_of_p_le_f
    (f : ℕ → ℝ) (p lam : ℝ) (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hf0 : f 0 = 0) (hf_mono : Monotone f) (hp : 0 < p)
    (h_reach : ∃ d : ℕ, p ≤ f d) :
    ∃ (tauStar : ℕ) (gStar : ℝ),
      1 ≤ tauStar ∧
      tauStar ≤ deltaStar f p h_reach ∧
      IsOnlinePolicy (thresholdPolicy tauStar) ∧
      IsReactivePolicy (thresholdPolicy tauStar) ∧
      IsCappedReactivePolicy f p (thresholdPolicy tauStar) ∧
      IsThresholdPolicy tauStar (thresholdPolicy tauStar) ∧
      HasBernoulliLongTermAvgCost lam h0.le h1 f p (thresholdPolicy tauStar) gStar ∧
      ∀ (π : Policy) (c : ℝ),
        IsOnlinePolicy π →
        HasBernoulliLongTermAvgCost lam h0.le h1 f p π c →
        gStar ≤ c := by
  obtain ⟨tauStar, gStar, h1', hle, rest⟩ :=
    exists_optimal_threshold_policy_of_p_le_f f p lam h0 h1 hf0 hf_mono hp.le h_reach
  exact ⟨tauStar, gStar, h1', hle.trans (max_le (deltaStar_pos h_reach hf0 hp) le_rfl), rest⟩

end Papers.arxiv_2204_14123
