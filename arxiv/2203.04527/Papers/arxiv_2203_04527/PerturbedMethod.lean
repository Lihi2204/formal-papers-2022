module

/-
Source paper attribution (adapted work):
Title: On the Stability of Krasnosel'skii-Mann Iterations
Authors: Hui Ouyang
Source: arXiv:2203.04527v2 (manuscript date 2022-03-25), https://arxiv.org/abs/2203.04527v2
Copyright: Copyright (c) 2022 Hui Ouyang (retained by the author under CC BY 4.0)
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
Warranty disclaimer: Provided "as is" without warranties of any kind (Section 5 of CC BY 4.0).
Modifications: This Lean 4 file is an AI-generated formalization adapted from the source preprint.
Non-endorsement: No endorsement by the original author is implied.
-/

public import PaperLib.Analysis.FormalizedPaper.FejerMonotone

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.LinearMap
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Convergence of the Perturbed or Approximate Method

Formalization of Section 3 of *On the Stability of Krasnosel'skiĭ–Mann Iterations* by Hui Ouyang
(`arXiv:2203.04527v2`, manuscript date March 25, 2022), deducing weak and strong convergence of
perturbed and approximate iterations involving nonexpansive maps in real Hilbert spaces from the
convergence of the associated translated basic methods.

## Main declarations

- `Papers.arxiv_2203_04527.approximateMethod_converges_of_translated`: weak and strong convergence
  of an approximate method `y (k + 1) = G k (y k) + e k` (`∑ ‖e k‖ < ∞`) from weak/strong
  convergence of all translated basic methods `ξ (k + 1) i = G (k + i) (ξ k i)`, `ξ 0 i = y i`.
- `Papers.arxiv_2203_04527.perturbedMethod_bounded`,
  `Papers.arxiv_2203_04527.perturbedMethod_converges`: boundedness, anchor-distance convergence,
  and weak/strong convergence of a perturbed and approximate method `x (k + 1) = F k (x k) + e k`.
- `Papers.arxiv_2203_04527.perturbedMethod_converges_of_sup_summable`: Lemaire-type stability
  specialization under uniform ball summability `∑ sup_{‖x‖ ≤ ρ} ‖F k x - G k x‖ < ∞` and
  `(1 + γ k)`-Lipschitz `F k`.
- `Papers.arxiv_2203_04527.approximateMethod_converges_in_closed`: stability of approximate methods
  when all translated basic methods converge weakly (resp. strongly) to points of a nonempty closed
  set `C`.

## Source correspondence

Anchored to `main.tex` (`\label{section:PerturbedApproximate}`):
- `\label{prop:PkConverge}`: `Papers.arxiv_2203_04527.approximateMethod_converges_of_translated`.
- `\label{theorem:GkWeakStrongConvergence}`: `Papers.arxiv_2203_04527.perturbedMethod_bounded`,
  `Papers.arxiv_2203_04527.perturbedMethod_converges`.
- `\label{cor:Fkxkconverge}`: `Papers.arxiv_2203_04527.perturbedMethod_converges_of_sup_summable`.
- `\label{corollary:stabilityxkconverge}`:
  `Papers.arxiv_2203_04527.approximateMethod_converges_in_closed`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2203_04527

section WeakNormBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_le_of_tendsto_toWeakSpace_of_forall_norm_le {u : ℕ → H} {v : H}
    (hu : Tendsto (fun k ↦ toWeakSpace ℝ H (u k)) atTop (𝓝 (toWeakSpace ℝ H v)))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ k, ‖u k‖ ≤ M) : ‖v‖ ≤ M := by
  by_cases hv : v = 0
  · rw [hv, norm_zero]; exact hM
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have heval : Tendsto (fun k ↦ ⟪v, u k⟫_ℝ) atTop (𝓝 ⟪v, v⟫_ℝ) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu) (innerSL ℝ v)
    have hle : ∀ k, ⟪v, u k⟫_ℝ ≤ ‖v‖ * M := fun k ↦
      (real_inner_le_norm v (u k)).trans (mul_le_mul_of_nonneg_left (hbound k) hv_pos.le)
    have hlim_le : ‖v‖ ^ 2 ≤ ‖v‖ * M := by
      rw [← real_inner_self_eq_norm_sq]
      exact le_of_tendsto heval (Eventually.of_forall hle)
    nlinarith

end WeakNormBound

section PerturbedAndApproximate

/-- Anchor-distance convergence and boundedness for a perturbed and approximate iteration
`x (k + 1) = F k (x k) + e k` when `F k` is `(1 + γ k)`-Lipschitz, `∑ γ k < ∞`,
`∑ ‖F k xBar - G k xBar‖ < ∞`, and `∑ ‖e k‖ < ∞`. -/
theorem perturbedMethod_bounded {H : Type*} [NormedAddCommGroup H]
    {G F : ℕ → H → H} {e x : ℕ → H}
    (hx_step : ∀ k, x (k + 1) = F k (x k) + e k)
    (he_sum : Summable (fun k ↦ ‖e k‖))
    {xBar : H} (hxBar : xBar ∈ ⋂ k : ℕ, Function.fixedPoints (G k))
    {γ : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (hγ_sum : Summable γ)
    (hFG_xBar : Summable (fun k ↦ ‖F k xBar - G k xBar‖))
    (hF_lip : ∀ (k : ℕ) (u v : H), ‖F k u - F k v‖ ≤ (1 + γ k) * ‖u - v‖) :
    (∃ l ≥ 0, Tendsto (fun k ↦ ‖x k - xBar‖) atTop (𝓝 l)) ∧
      Bornology.IsBounded (Set.range x) := by
  have hxBar_fix : ∀ k, G k xBar = xBar := fun k ↦ by
    rw [Set.mem_iInter] at hxBar
    exact Function.mem_fixedPoints_iff.mp (hxBar k)
  have hrec : ∀ k : ℕ, ‖x (k + 1) - xBar‖ ≤
      (1 + γ k) * ‖x k - xBar‖ - (0 : ℝ) + (‖F k xBar - G k xBar‖ + ‖e k‖) := fun k ↦ by
    rw [sub_zero, hx_step k]
    calc ‖F k (x k) + e k - xBar‖
        = ‖(F k (x k) - F k xBar) + (F k xBar - G k xBar) + e k‖ := by
          rw [hxBar_fix k]; abel_nf
      _ ≤ ‖(F k (x k) - F k xBar) + (F k xBar - G k xBar)‖ + ‖e k‖ := norm_add_le _ _
      _ ≤ ‖F k (x k) - F k xBar‖ + ‖F k xBar - G k xBar‖ + ‖e k‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (1 + γ k) * ‖x k - xBar‖ + ‖F k xBar - G k xBar‖ + ‖e k‖ := by
          linarith [hF_lip k (x k) xBar]
      _ = (1 + γ k) * ‖x k - xBar‖ + (‖F k xBar - G k xBar‖ + ‖e k‖) := by ring
  have hrs := robbins_siegmund_deterministic (u := fun k ↦ ‖x k - xBar‖)
    (fun _ ↦ norm_nonneg _) hγ (fun _ ↦ le_rfl)
    (fun _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) hrec hγ_sum (hFG_xBar.add he_sum)
  obtain ⟨M, hM⟩ := hrs.1
  have hbdd : Bornology.IsBounded (Set.range x) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max M 0 + ‖xBar‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hkM : ‖x k - xBar‖ ≤ M := hM (Set.mem_range_self k)
    calc ‖x k‖ = ‖(x k - xBar) + xBar‖ := by abel_nf
      _ ≤ ‖x k - xBar‖ + ‖xBar‖ := norm_add_le _ _
      _ ≤ max M 0 + ‖xBar‖ := add_le_add (hkM.trans (le_max_left M 0)) le_rfl
  exact ⟨hrs.2.2.2, hbdd⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Convergence of the approximate method `y (k + 1) = G k (y k) + e k` (`∑ ‖e k‖ < ∞`) from weak
(resp. strong) convergence of all translated basic methods `ξ (k + 1) i = G (k + i) (ξ k i)` with
`ξ 0 i = y i`. -/
theorem approximateMethod_converges_of_translated {G : ℕ → H → H}
    (hG : ∀ k, LipschitzWith 1 (G k)) {e y : ℕ → H} (ξ : ℕ → ℕ → H)
    (hy_step : ∀ k, y (k + 1) = G k (y k) + e k)
    (hξ0 : ∀ i, ξ 0 i = y i)
    (hξ_step : ∀ k i, ξ (k + 1) i = G (k + i) (ξ k i))
    (he_sum : Summable (fun k ↦ ‖e k‖)) (ξLim : ℕ → H)
    (hξ_weak : ∀ i,
      Tendsto (fun k ↦ toWeakSpace ℝ H (ξ k i)) atTop (𝓝 (toWeakSpace ℝ H (ξLim i)))) :
    (∃ xBar : H, Tendsto ξLim atTop (𝓝 xBar)) ∧
      (∀ xBar : H, Tendsto ξLim atTop (𝓝 xBar) →
        Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H xBar))) ∧
      ((∀ i, Tendsto (fun k ↦ ξ k i) atTop (𝓝 (ξLim i))) →
        ∀ xBar : H, Tendsto ξLim atTop (𝓝 xBar) → Tendsto y atTop (𝓝 xBar)) := by
  have hshift_step : ∀ (k i : ℕ), ‖ξ k (i + 1) - ξ (k + 1) i‖ ≤ ‖e i‖ := fun k i ↦ by
    induction k with
    | zero =>
      rw [hξ0 (i + 1), hξ_step 0 i, hξ0 i, zero_add, hy_step i, add_sub_cancel_left]
    | succ k ih =>
      rw [hξ_step k (i + 1), hξ_step (k + 1) i]
      have hidx : k + (i + 1) = k + 1 + i := by omega
      rw [hidx]
      have hdist : ‖G (k + 1 + i) (ξ k (i + 1)) - G (k + 1 + i) (ξ (k + 1) i)‖ ≤
          ‖ξ k (i + 1) - ξ (k + 1) i‖ := by
        simpa [dist_eq_norm] using (hG (k + 1 + i)).dist_le_mul (ξ k (i + 1)) (ξ (k + 1) i)
      exact hdist.trans ih
  have hy_xi_le : ∀ (i k : ℕ), ‖y (i + 1 + k) - ξ (k + 1) i‖ ≤
      ∑ j ∈ Finset.Ico i (i + 1 + k), ‖e j‖ := by
    intro i k
    have htel : ∀ t ≤ k + 1, ‖ξ 0 (i + k + 1) - ξ t (i + k + 1 - t)‖ ≤
        ∑ j ∈ Finset.range t, ‖e (i + k - j)‖ := fun t ht ↦ by
      induction t with
      | zero => simp
      | succ t ih =>
        have ht_le : t ≤ k + 1 := Nat.le_of_succ_le ht
        have htri : ‖ξ 0 (i + k + 1) - ξ (t + 1) (i + k + 1 - (t + 1))‖ ≤
            ‖ξ 0 (i + k + 1) - ξ t (i + k + 1 - t)‖ +
              ‖ξ t (i + k + 1 - t) - ξ (t + 1) (i + k + 1 - (t + 1))‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        have hstep_idx : i + k + 1 - t = (i + k - t) + 1 := by omega
        have hstep_idx2 : i + k + 1 - (t + 1) = i + k - t := by omega
        have hstep_bound :
            ‖ξ t (i + k + 1 - t) - ξ (t + 1) (i + k + 1 - (t + 1))‖ ≤ ‖e (i + k - t)‖ := by
          rw [hstep_idx, hstep_idx2]
          exact hshift_step t (i + k - t)
        rw [Finset.sum_range_succ]
        linarith [ih ht_le]
    have hmain := htel (k + 1) le_rfl
    have hzero : ξ 0 (i + k + 1) = y (i + 1 + k) := by
      rw [hξ0, show i + k + 1 = i + 1 + k by omega]
    have hright : i + k + 1 - (k + 1) = i := by omega
    rw [hzero, hright] at hmain
    have hsum_eq : ∑ j ∈ Finset.range (k + 1), ‖e (i + k - j)‖ =
        ∑ j ∈ Finset.Ico i (i + 1 + k), ‖e j‖ := by
      rw [show i + 1 + k = i + (k + 1) by omega, Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_bij (fun j _ ↦ k - j)
        (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega))
        (fun a ha b hb hab ↦ by rw [Finset.mem_range] at ha hb; omega)
        (fun b hb ↦ ⟨k - b, Finset.mem_range.mpr (by rw [Finset.mem_range] at hb; omega),
          by rw [Finset.mem_range] at hb; omega⟩)
        (fun j hj ↦ ?_)
      rw [Finset.mem_range] at hj
      rw [show i + (k - j) = i + k - j by omega]
    rwa [hsum_eq] at hmain
  have hxi_diff_le : ∀ (i p k : ℕ), p ≤ k →
      ‖ξ (k - p) (i + p) - ξ k i‖ ≤ ∑ j ∈ Finset.Ico i (i + p), ‖e j‖ := by
    intro i p k hpk
    have htel : ∀ t ≤ p, ‖ξ (k - p) (i + p) - ξ (k - p + t) (i + p - t)‖ ≤
        ∑ j ∈ Finset.range t, ‖e (i + p - 1 - j)‖ := fun t ht ↦ by
      induction t with
      | zero => simp
      | succ t ih =>
        have ht_le : t ≤ p := Nat.le_of_succ_le ht
        have htri : ‖ξ (k - p) (i + p) - ξ (k - p + (t + 1)) (i + p - (t + 1))‖ ≤
            ‖ξ (k - p) (i + p) - ξ (k - p + t) (i + p - t)‖ +
              ‖ξ (k - p + t) (i + p - t) - ξ (k - p + (t + 1)) (i + p - (t + 1))‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        have hidx1 : i + p - t = (i + p - 1 - t) + 1 := by omega
        have hidx2 : i + p - (t + 1) = i + p - 1 - t := by omega
        have hidx3 : k - p + (t + 1) = (k - p + t) + 1 := by omega
        have hstep_b :
            ‖ξ (k - p + t) (i + p - t) - ξ (k - p + (t + 1)) (i + p - (t + 1))‖ ≤
              ‖e (i + p - 1 - t)‖ := by
          rw [hidx1, hidx2, hidx3]
          exact hshift_step (k - p + t) (i + p - 1 - t)
        rw [Finset.sum_range_succ]
        linarith [ih ht_le]
    have hmain := htel p le_rfl
    have hk_eq : k - p + p = k := Nat.sub_add_cancel hpk
    have hi_eq : i + p - p = i := Nat.add_sub_cancel i p
    rw [hk_eq, hi_eq] at hmain
    have hsum_eq : ∑ j ∈ Finset.range p, ‖e (i + p - 1 - j)‖ =
        ∑ j ∈ Finset.Ico i (i + p), ‖e j‖ := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_bij (fun j _ ↦ p - 1 - j)
        (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega))
        (fun a ha b hb hab ↦ by rw [Finset.mem_range] at ha hb; omega)
        (fun b hb ↦ ⟨p - 1 - b, Finset.mem_range.mpr (by rw [Finset.mem_range] at hb; omega),
          by rw [Finset.mem_range] at hb; omega⟩)
        (fun j hj ↦ ?_)
      rw [Finset.mem_range] at hj
      rw [show i + (p - 1 - j) = i + p - 1 - j by omega]
    rwa [hsum_eq] at hmain
  have hξLim_cauchy : ∀ (i p : ℕ), ‖ξLim (i + p) - ξLim i‖ ≤
      ∑ j ∈ Finset.Ico i (i + p), ‖e j‖ := fun i p ↦ by
    have hsub_weak : Tendsto (fun m : ℕ ↦ toWeakSpace ℝ H (ξ m (i + p) - ξ (m + p) i))
        atTop (𝓝 (toWeakSpace ℝ H (ξLim (i + p) - ξLim i))) := by
      have h1 := hξ_weak (i + p)
      have h2 : Tendsto (fun m ↦ toWeakSpace ℝ H (ξ (m + p) i)) atTop
          (𝓝 (toWeakSpace ℝ H (ξLim i))) :=
        (hξ_weak i).comp (tendsto_add_atTop_nat p)
      simpa only [map_sub] using h1.sub h2
    refine norm_le_of_tendsto_toWeakSpace_of_forall_norm_le hsub_weak
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun m ↦ ?_
    have h := hxi_diff_le i p (m + p) (Nat.le_add_left p m)
    simpa only [Nat.add_sub_cancel] using h
  have htail_bound : ∀ ε > (0 : ℝ), ∃ I₀ : ℕ, ∀ i ≥ I₀, ∀ p : ℕ,
      ∑ j ∈ Finset.Ico i (i + p), ‖e j‖ < ε := fun ε hε ↦ by
    obtain ⟨I₀, hI₀⟩ := Metric.tendsto_atTop.mp he_sum.hasSum.tendsto_sum_nat (ε / 2) (half_pos hε)
    refine ⟨I₀, fun i hi p ↦ ?_⟩
    have h1 : |∑ j ∈ Finset.range (i + p), ‖e j‖ - ∑' j, ‖e j‖| < ε / 2 := hI₀ (i + p) (by omega)
    have h2 : |∑ j ∈ Finset.range i, ‖e j‖ - ∑' j, ‖e j‖| < ε / 2 := hI₀ i hi
    have hdiff : ∑ j ∈ Finset.Ico i (i + p), ‖e j‖ =
        ∑ j ∈ Finset.range (i + p), ‖e j‖ - ∑ j ∈ Finset.range i, ‖e j‖ := by
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right i p), add_sub_cancel_left]
    rw [abs_lt] at h1 h2
    linarith
  have hcauchy : CauchySeq ξLim := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨I₀, hI₀⟩ := htail_bound ε hε
    refine ⟨I₀, fun m hm n hn ↦ ?_⟩
    rcases le_total m n with hmn | hnm
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hmn
      rw [dist_comm, dist_eq_norm]
      exact (hξLim_cauchy m p).trans_lt (hI₀ m hm p)
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hnm
      rw [dist_eq_norm]
      exact (hξLim_cauchy n p).trans_lt (hI₀ n hn p)
  obtain ⟨xBar, hxBar_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨⟨xBar, hxBar_lim⟩, fun xBar' hxBar'_lim ↦ ?_, fun hξ_strong xBar' hxBar'_lim ↦ ?_⟩
  · rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro u
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_cases hu0 : u = 0
    · refine ⟨0, fun k _ ↦ ?_⟩
      simpa [hu0] using hε
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hξ_u : Tendsto (fun i ↦ u (ξLim i)) atTop (𝓝 (u xBar')) :=
        (u.continuous.tendsto xBar').comp hxBar'_lim
      obtain ⟨I₁, hI₁⟩ := Metric.tendsto_atTop.mp hξ_u (ε / 3) (by positivity)
      obtain ⟨I₂, hI₂⟩ := htail_bound (ε / (3 * ‖u‖)) (by positivity)
      let I : ℕ := max I₁ I₂
      have hu_weak_I := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hξ_weak I)) u
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hu_weak_I (ε / 3) (by positivity)
      refine ⟨I + 1 + K, fun n hn ↦ ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      have h1 : |u (y (I + 1 + K + k)) - u (ξ (K + k + 1) I)| < ε / 3 := by
        have hsub_u : u (y (I + 1 + K + k)) - u (ξ (K + k + 1) I) =
            u (y (I + 1 + (K + k)) - ξ ((K + k) + 1) I) := by
          rw [← map_sub, show I + 1 + K + k = I + 1 + (K + k) by omega]
        rw [hsub_u]
        have hbd1 : ‖u (y (I + 1 + (K + k)) - ξ ((K + k) + 1) I)‖ ≤
            ‖u‖ * ‖y (I + 1 + (K + k)) - ξ ((K + k) + 1) I‖ := u.le_opNorm _
        have hbd2 := hy_xi_le I (K + k)
        have hbd3 := hI₂ I (le_max_right I₁ I₂) (1 + (K + k))
        rw [show I + (1 + (K + k)) = I + 1 + (K + k) by omega] at hbd3
        have hlt : ‖u‖ * ‖y (I + 1 + (K + k)) - ξ ((K + k) + 1) I‖ < ‖u‖ * (ε / (3 * ‖u‖)) :=
          mul_lt_mul_of_pos_left (hbd2.trans_lt hbd3) hu_pos
        have hsimp : ‖u‖ * (ε / (3 * ‖u‖)) = ε / 3 := by field_simp [hu_pos.ne']
        rw [Real.norm_eq_abs] at hbd1
        linarith
      have h2 : |u (ξ (K + k + 1) I) - u (ξLim I)| < ε / 3 := by
        simpa [Real.dist_eq, add_assoc] using hK (K + k + 1) (by omega)
      have h3 : |u (ξLim I) - u xBar'| < ε / 3 := by
        simpa [Real.dist_eq] using hI₁ I (le_max_left I₁ I₂)
      rw [Real.dist_eq]
      have htri : |u (y (I + 1 + K + k)) - u xBar'| ≤
          |u (y (I + 1 + K + k)) - u (ξ (K + k + 1) I)| +
            |u (ξ (K + k + 1) I) - u (ξLim I)| + |u (ξLim I) - u xBar'| := by
        have h12 := abs_add_le (u (y (I + 1 + K + k)) - u (ξ (K + k + 1) I))
          (u (ξ (K + k + 1) I) - u (ξLim I))
        have h123 := abs_add_le (u (y (I + 1 + K + k)) - u (ξLim I)) (u (ξLim I) - u xBar')
        rw [sub_add_sub_cancel] at h12 h123
        linarith
      linarith
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨J₁, hJ₁⟩ := Metric.tendsto_atTop.mp hxBar'_lim (ε / 3) (by positivity)
    obtain ⟨J₂, hJ₂⟩ := htail_bound (ε / 3) (by positivity)
    let J : ℕ := max J₁ J₂
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hξ_strong J) (ε / 3) (by positivity)
    refine ⟨J + 1 + N, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h1 : ‖y (J + 1 + N + k) - ξ (N + k + 1) J‖ < ε / 3 := by
      have heq : J + 1 + N + k = J + 1 + (N + k) := by omega
      rw [heq]
      have hbd1 := hy_xi_le J (N + k)
      have hbd2 := hJ₂ J (le_max_right J₁ J₂) (1 + (N + k))
      rw [show J + (1 + (N + k)) = J + 1 + (N + k) by omega] at hbd2
      linarith
    have h2 : ‖ξ (N + k + 1) J - ξLim J‖ < ε / 3 := by
      simpa [dist_eq_norm, add_assoc] using hN (N + k + 1) (by omega)
    have h3 : ‖ξLim J - xBar'‖ < ε / 3 := by
      simpa [dist_eq_norm] using hJ₁ J (le_max_left J₁ J₂)
    rw [dist_eq_norm]
    have htri : ‖y (J + 1 + N + k) - xBar'‖ ≤
        ‖y (J + 1 + N + k) - ξ (N + k + 1) J‖ +
          ‖ξ (N + k + 1) J - ξLim J‖ + ‖ξLim J - xBar'‖ := by
      calc ‖y (J + 1 + N + k) - xBar'‖
          = ‖(y (J + 1 + N + k) - ξ (N + k + 1) J) +
              (ξ (N + k + 1) J - ξLim J) + (ξLim J - xBar')‖ := by abel_nf
        _ ≤ ‖(y (J + 1 + N + k) - ξ (N + k + 1) J) + (ξ (N + k + 1) J - ξLim J)‖ +
              ‖ξLim J - xBar'‖ := norm_add_le _ _
        _ ≤ ‖y (J + 1 + N + k) - ξ (N + k + 1) J‖ + ‖ξ (N + k + 1) J - ξLim J‖ +
              ‖ξLim J - xBar'‖ := add_le_add (norm_add_le _ _) le_rfl
    linarith

/-- Weak and strong convergence of a perturbed and approximate iteration
`x (k + 1) = F k (x k) + e k` from weak (resp. strong) convergence of all translated basic
methods `ξ (k + 1) i = G (k + i) (ξ k i)` (`ξ 0 i = x i`) when `∑ ‖F k (x k) - G k (x k)‖ < ∞`
and `∑ ‖e k‖ < ∞`. -/
theorem perturbedMethod_converges {G F : ℕ → H → H} (hG : ∀ k, LipschitzWith 1 (G k))
    {e x : ℕ → H} (ξ : ℕ → ℕ → H)
    (hx_step : ∀ k, x (k + 1) = F k (x k) + e k)
    (hξ0 : ∀ i, ξ 0 i = x i)
    (hξ_step : ∀ k i, ξ (k + 1) i = G (k + i) (ξ k i))
    (he_sum : Summable (fun k ↦ ‖e k‖))
    (hFG_sum : Summable (fun k ↦ ‖F k (x k) - G k (x k)‖))
    (ξLim : ℕ → H)
    (hξ_weak : ∀ i,
      Tendsto (fun k ↦ toWeakSpace ℝ H (ξ k i)) atTop (𝓝 (toWeakSpace ℝ H (ξLim i)))) :
    (∃ xBar : H, Tendsto ξLim atTop (𝓝 xBar)) ∧
      (∀ xBar : H, Tendsto ξLim atTop (𝓝 xBar) →
        Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xBar))) ∧
      ((∀ i, Tendsto (fun k ↦ ξ k i) atTop (𝓝 (ξLim i))) →
        ∀ xBar : H, Tendsto ξLim atTop (𝓝 xBar) → Tendsto x atTop (𝓝 xBar)) := by
  let eTilde : ℕ → H := fun k ↦ F k (x k) - G k (x k) + e k
  have hx_tilde : ∀ k, x (k + 1) = G k (x k) + eTilde k := fun k ↦ by
    rw [hx_step k]
    dsimp only [eTilde]
    abel
  have heTilde_sum : Summable (fun k ↦ ‖eTilde k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ norm_add_le (F k (x k) - G k (x k)) (e k)) (hFG_sum.add he_sum)
  exact approximateMethod_converges_of_translated hG ξ hx_tilde hξ0 hξ_step heTilde_sum ξLim hξ_weak

/-- Uniform ball-supremum perturbation stability: weak and strong convergence of
`x (k + 1) = F k (x k)` from convergence of translated basic methods
`ξ (k + 1) i = G (k + i) (ξ k i)`, `∑ sSup {‖F k u - G k u‖ | ‖u‖ ≤ ρ} < ∞` for all `ρ > 0`, and
`(1 + γ k)`-Lipschitz `F k`. -/
theorem perturbedMethod_converges_of_sup_summable {γ : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    (hγ_sum : Summable γ) {G F : ℕ → H → H} (hG : ∀ k, LipschitzWith 1 (G k))
    (hF_lip : ∀ (k : ℕ) (u v : H), ‖F k u - F k v‖ ≤ (1 + γ k) * ‖u - v‖)
    {x : ℕ → H} (ξ : ℕ → ℕ → H)
    (hx_step : ∀ k, x (k + 1) = F k (x k))
    (hξ0 : ∀ i, ξ 0 i = x i)
    (hξ_step : ∀ k i, ξ (k + 1) i = G (k + i) (ξ k i))
    (hfix : (⋂ k : ℕ, Function.fixedPoints (G k)).Nonempty)
    (hsup : ∀ ρ > (0 : ℝ),
      Summable (fun k ↦ sSup ((fun u : H ↦ ‖F k u - G k u‖) '' Metric.closedBall 0 ρ)))
    (ξLim : ℕ → H) :
    ((∀ i, Tendsto (fun k ↦ toWeakSpace ℝ H (ξ k i)) atTop (𝓝 (toWeakSpace ℝ H (ξLim i)))) →
        ∃ xBar : H, Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xBar))) ∧
      ((∀ i, Tendsto (fun k ↦ ξ k i) atTop (𝓝 (ξLim i))) →
        ∃ xBar : H, Tendsto x atTop (𝓝 xBar)) := by
  have hBdd : ∀ (k : ℕ) (ρ : ℝ), 0 ≤ ρ →
      BddAbove ((fun u : H ↦ ‖F k u - G k u‖) '' Metric.closedBall 0 ρ) := fun k ρ hρ ↦ by
    refine ⟨(2 + γ k) * ρ + ‖F k 0 - G k 0‖, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hu_norm : ‖u‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hF0 : ‖F k u - F k 0‖ ≤ (1 + γ k) * ρ := by
      have h := hF_lip k u 0
      rw [sub_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_left hu_norm (by linarith [hγ k]))
    have hG0 : ‖G k 0 - G k u‖ ≤ ρ := by
      have h : ‖G k 0 - G k u‖ ≤ ‖0 - u‖ := by
        simpa [dist_eq_norm] using (hG k).dist_le_mul 0 u
      rw [zero_sub, norm_neg] at h
      exact h.trans hu_norm
    have htri : ‖F k u - G k u‖ ≤ ‖F k u - F k 0‖ + ‖F k 0 - G k 0‖ + ‖G k 0 - G k u‖ := by
      calc ‖F k u - G k u‖ = ‖(F k u - F k 0) + (F k 0 - G k 0) + (G k 0 - G k u)‖ := by abel_nf
        _ ≤ ‖(F k u - F k 0) + (F k 0 - G k 0)‖ + ‖G k 0 - G k u‖ := norm_add_le _ _
        _ ≤ ‖F k u - F k 0‖ + ‖F k 0 - G k 0‖ + ‖G k 0 - G k u‖ :=
            add_le_add (norm_add_le _ _) le_rfl
    linarith
  obtain ⟨xBar0, hxBar0⟩ := hfix
  let ρ₀ : ℝ := max 1 ‖xBar0‖
  have hρ₀_pos : 0 < ρ₀ := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖xBar0‖)
  have hxBar0_ball : xBar0 ∈ Metric.closedBall (0 : H) ρ₀ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_max_right (1 : ℝ) ‖xBar0‖
  have hFG_xBar0 : Summable (fun k ↦ ‖F k xBar0 - G k xBar0‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ le_csSup (hBdd k ρ₀ hρ₀_pos.le) (Set.mem_image_of_mem _ hxBar0_ball))
      (hsup ρ₀ hρ₀_pos)
  have hx_step' : ∀ k, x (k + 1) = F k (x k) + (0 : H) := fun k ↦ by rw [hx_step k, add_zero]
  have hbdd := (perturbedMethod_bounded hx_step' (by simp) hxBar0 hγ hγ_sum hFG_xBar0 hF_lip).2
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let ρBar : ℝ := max 1 C
  have hρBar_pos : 0 < ρBar := lt_of_lt_of_le zero_lt_one (le_max_left 1 C)
  have hx_ball : ∀ k, x k ∈ Metric.closedBall (0 : H) ρBar := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hC (x k) (Set.mem_range_self k)).trans (le_max_right 1 C)
  have hFG_x : Summable (fun k ↦ ‖F k (x k) - G k (x k)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ le_csSup (hBdd k ρBar hρBar_pos.le) (Set.mem_image_of_mem _ (hx_ball k)))
      (hsup ρBar hρBar_pos)
  refine ⟨fun hξ_weak ↦ ?_, fun hξ_strong ↦ ?_⟩
  · have hconv := perturbedMethod_converges hG ξ hx_step' hξ0 hξ_step (by simp) hFG_x ξLim hξ_weak
    obtain ⟨xBar, hxBar_lim⟩ := hconv.1
    exact ⟨xBar, hconv.2.1 xBar hxBar_lim⟩
  · have hξ_weak : ∀ i,
        Tendsto (fun k ↦ toWeakSpace ℝ H (ξ k i)) atTop (𝓝 (toWeakSpace ℝ H (ξLim i))) :=
      fun i ↦ ((toWeakSpaceCLM ℝ H).continuous.tendsto (ξLim i)).comp (hξ_strong i)
    have hconv := perturbedMethod_converges hG ξ hx_step' hξ0 hξ_step (by simp) hFG_x ξLim hξ_weak
    obtain ⟨xBar, hxBar_lim⟩ := hconv.1
    exact ⟨xBar, hconv.2.2 hξ_strong xBar hxBar_lim⟩

/-- Stability of approximate methods in a closed set `C`: if every translated basic method converges
weakly (resp. strongly) to a point in `C`, then the approximate sequence `x` converges weakly
(resp. strongly) to a point in `C`. -/
theorem approximateMethod_converges_in_closed {G : ℕ → H → H} (hG : ∀ k, LipschitzWith 1 (G k))
    {e x : ℕ → H} (ξ : ℕ → ℕ → H)
    (he_sum : Summable (fun k ↦ ‖e k‖))
    (hx_step : ∀ k, x (k + 1) = G k (x k) + e k)
    (hξ0 : ∀ i, ξ 0 i = x i)
    (hξ_step : ∀ k i, ξ (k + 1) i = G (k + i) (ξ k i))
    {C : Set H} (hC_closed : IsClosed C) :
    ((∀ i, ∃ z ∈ C,
        Tendsto (fun k ↦ toWeakSpace ℝ H (ξ k i)) atTop (𝓝 (toWeakSpace ℝ H z))) →
        ∃ xBar ∈ C, Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xBar))) ∧
      ((∀ i, ∃ z ∈ C, Tendsto (fun k ↦ ξ k i) atTop (𝓝 z)) →
        ∃ xBar ∈ C, Tendsto x atTop (𝓝 xBar)) := by
  classical
  refine ⟨fun hweak ↦ ?_, fun hstrong ↦ ?_⟩
  · let ξLim : ℕ → H := fun i ↦ (hweak i).choose
    have hξ_mem : ∀ i, ξLim i ∈ C := fun i ↦ (hweak i).choose_spec.1
    have hξ_lim : ∀ i,
        Tendsto (fun k ↦ toWeakSpace ℝ H (ξ k i)) atTop (𝓝 (toWeakSpace ℝ H (ξLim i))) :=
      fun i ↦ (hweak i).choose_spec.2
    have hconv :=
      approximateMethod_converges_of_translated hG ξ hx_step hξ0 hξ_step he_sum ξLim hξ_lim
    obtain ⟨xBar, hxBar_lim⟩ := hconv.1
    have hxBar_mem : xBar ∈ C := hC_closed.mem_of_tendsto hxBar_lim (Eventually.of_forall hξ_mem)
    exact ⟨xBar, hxBar_mem, hconv.2.1 xBar hxBar_lim⟩
  · let ξLim : ℕ → H := fun i ↦ (hstrong i).choose
    have hξ_mem : ∀ i, ξLim i ∈ C := fun i ↦ (hstrong i).choose_spec.1
    have hξ_lim : ∀ i, Tendsto (fun k ↦ ξ k i) atTop (𝓝 (ξLim i)) :=
      fun i ↦ (hstrong i).choose_spec.2
    have hξ_weak : ∀ i,
        Tendsto (fun k ↦ toWeakSpace ℝ H (ξ k i)) atTop (𝓝 (toWeakSpace ℝ H (ξLim i))) :=
      fun i ↦ ((toWeakSpaceCLM ℝ H).continuous.tendsto (ξLim i)).comp (hξ_lim i)
    have hconv :=
      approximateMethod_converges_of_translated hG ξ hx_step hξ0 hξ_step he_sum ξLim hξ_weak
    obtain ⟨xBar, hxBar_lim⟩ := hconv.1
    have hxBar_mem : xBar ∈ C := hC_closed.mem_of_tendsto hxBar_lim (Eventually.of_forall hξ_mem)
    exact ⟨xBar, hxBar_mem, hconv.2.2 hξ_lim xBar hxBar_lim⟩

end PerturbedAndApproximate

end Papers.arxiv_2203_04527
