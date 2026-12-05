module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Continelli, "Asymptotic flocking for
   the Cucker-Smale model with time variable time delays", arXiv:2206.11770,
   https://arxiv.org/abs/2206.11770, DOI: https://doi.org/10.1007/s10440-023-00625-y. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2206_11770.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Delayed Cucker–Smale Flocking Model: Preliminary Estimates and Stepwise Contractions

This module establishes the Section 2 preliminary estimates for classical global solutions to the
delayed Cucker–Smale flocking system with time-varying delay $\tau(t) \in [0, \bar{\tau}]$,
following Elisa Continelli, *Asymptotic flocking for the Cucker-Smale model with time variable time
delays* (`arXiv:2206.11770`).

## Main declarations

* **Directional velocity window invariance**:
  `inner_vel_le_dirVelWindowMax`, `dirVelWindowMin_le_inner_vel`,
  `dirVelWindowMin_le_inner_and_le_dirVelWindowMax`.
* **Stepwise velocity diameter monotonicity**:
  `velStepDiameter_succ_le`, `velStepDiameter_antitone`.
* **Uniform velocity and delayed spatial distance bounds**:
  `norm_vel_le_initVelRadius`, `norm_delayed_pos_sub_le`,
  `norm_pos_sub_delayed_le`.
* **Directional and stepwise exponential contractions**:
  `inner_vel_le_exp_add_dirVelWindowMax`, `exp_add_dirVelWindowMin_le_inner_vel`,
  `dirVelDiff_le_exp_add_velStepDiameter`,
  `velStepDiameter_succ_le_exp_velocityDiameter_add`.
* **Interaction influence and weight lower bounds**:
  `psiSub_le_apply_norm_pos_sub_delayed`,
  `exp_mul_flockingPhi_le_apply_norm_pos_sub_delayed`,
  `exp_mul_flockingPhi_div_le_cuckerSmaleWeight`.
* **Three-step velocity diameter contraction**:
  `velocityDiameter_mul_le_one_sub_integral_flockingPhi_mul`,
  `velStepDiameter_succ_le_one_sub_exp_mul_integral_flockingPhi_mul`.

## Source correspondence

* `main.tex`, Section 2:
  * `\label{lemma1}`, `\label{inpro}`: `inner_vel_le_dirVelWindowMax`,
    `dirVelWindowMin_le_inner_vel`, `dirVelWindowMin_le_inner_and_le_dirVelWindowMax`.
  * `\label{lemma2}`, `\label{dec}`: `velStepDiameter_succ_le`, `velStepDiameter_antitone`.
  * `\label{bounvel}`: `norm_vel_le_initVelRadius`.
  * `\label{dist}`: `norm_delayed_pos_sub_le`, `norm_pos_sub_delayed_le`.
  * `\label{disug}`, `\label{Mm}`, `\label{dvij}`, `\label{n+1}`:
    `inner_vel_le_exp_add_dirVelWindowMax`, `exp_add_dirVelWindowMin_le_inner_vel`,
    `dirVelDiff_le_exp_add_velStepDiameter`,
    `velStepDiameter_succ_le_exp_velocityDiameter_add`.
  * `\label{lowerbound}`, `\label{pesi1}`: `psiSub_le_apply_norm_pos_sub_delayed`,
    `exp_mul_flockingPhi_le_apply_norm_pos_sub_delayed`,
    `exp_mul_flockingPhi_div_le_cuckerSmaleWeight`.
  * `\label{lemma3}`, `\label{dv}`, `\label{n-2}`:
    `velocityDiameter_mul_le_one_sub_integral_flockingPhi_mul`,
    `velStepDiameter_succ_le_one_sub_exp_mul_integral_flockingPhi_mul`.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2206_11770

/-! ### 1. Private Calculus and Geometric Helpers -/

private lemma antitoneOn_Icc_of_hasDerivAt_nonpos {a b : ℝ} {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf' : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hf'₀ : ∀ x ∈ Set.Ioo a b, f' x ≤ 0) : AntitoneOn f (Set.Icc a b) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Icc a b) hf ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (hf' x hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact hf'₀ x hx

private lemma exists_unit_inner_eq_norm {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : 0 < ‖u‖) :
    ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ = 1 ∧ inner ℝ u w = ‖u‖ := by
  refine ⟨‖u‖⁻¹ • u, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu, inv_mul_cancel₀ hu.ne']
  · rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc, inv_mul_cancel₀ hu.ne',
      one_mul]

private lemma antitoneOn_exp_mul_inner_vel_sub {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} {τ : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hN : 2 ≤ N) (hτBar : 0 < τBar)
    (hψ_pos : ∀ r, 0 < ψ r) (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    (hSol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v)
    (w : EuclideanSpace ℝ (Fin d)) (i : Fin N) {a b B : ℝ} (ha : 0 ≤ a)
    (hdelay : ∀ s ∈ Set.Ioo a b, ∀ l : Fin N, inner ℝ (v l (s - τ s)) w ≤ B)
    (hcur : ∀ s ∈ Set.Ioo a b, inner ℝ (v i s) w ≤ B) :
    AntitoneOn (fun s ↦ Real.exp (influenceSupNorm ψ * (s - a)) * (inner ℝ (v i s) w - B))
      (Set.Icc a b) := by
  set K := influenceSupNorm ψ
  have hsub_Ici : Set.Icc a b ⊆ Set.Ici (-τBar) := fun s hs ↦ by
    simp only [Set.mem_Ici]
    linarith [hs.1]
  have hcont : ContinuousOn (fun s ↦ Real.exp (K * (s - a)) * (inner ℝ (v i s) w - B))
      (Set.Icc a b) := by
    have hcont_exp : ContinuousOn (fun s ↦ Real.exp (K * (s - a))) (Set.Icc a b) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    have hcont_in : ContinuousOn (fun s ↦ inner ℝ (v i s) w - B) (Set.Icc a b) :=
      (((hSol.continuousOn_vel i).mono hsub_Ici).inner continuousOn_const).sub continuousOn_const
    exact hcont_exp.mul hcont_in
  refine antitoneOn_Icc_of_hasDerivAt_nonpos hcont (f' := fun s ↦
    K * Real.exp (K * (s - a)) * (inner ℝ (v i s) w - B) +
      Real.exp (K * (s - a)) *
        ∑ l ∈ Finset.univ.erase i,
          cuckerSmaleWeight ψ τ x i l s * (inner ℝ (v l (s - τ s)) w - inner ℝ (v i s) w)) ?_ ?_
  · intro s hs
    have hs_pos : 0 < s := lt_of_le_of_lt ha hs.1
    have hd_exp : HasDerivAt (fun r ↦ Real.exp (K * (r - a))) (K * Real.exp (K * (s - a))) s := by
      simpa [mul_one, mul_comm] using
        (((hasDerivAt_id s).sub_const a).const_mul K).exp
    have hd_in : HasDerivAt (fun r ↦ inner ℝ (v i r) w - B)
        (∑ l ∈ Finset.univ.erase i,
          cuckerSmaleWeight ψ τ x i l s * (inner ℝ (v l (s - τ s)) w - inner ℝ (v i s) w)) s :=
      (hSol.hasDerivAt_inner_vel i w hs_pos).sub_const B
    exact hd_exp.mul hd_in
  · intro s hs
    have hsum_le : ∑ l ∈ Finset.univ.erase i,
          cuckerSmaleWeight ψ τ x i l s * (inner ℝ (v l (s - τ s)) w - inner ℝ (v i s) w) ≤
        K * (B - inner ℝ (v i s) w) := by
      calc
        ∑ l ∈ Finset.univ.erase i,
            cuckerSmaleWeight ψ τ x i l s * (inner ℝ (v l (s - τ s)) w - inner ℝ (v i s) w)
            ≤ ∑ l ∈ Finset.univ.erase i,
                cuckerSmaleWeight ψ τ x i l s * (B - inner ℝ (v i s) w) := by
          refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left ?_
            (cuckerSmaleWeight_nonneg hN (fun r ↦ (hψ_pos r).le) τ x i l s)
          linarith [hdelay s hs l]
        _ = (∑ l ∈ Finset.univ.erase i, cuckerSmaleWeight ψ τ x i l s) *
              (B - inner ℝ (v i s) w) := (Finset.sum_mul _ _ _).symm
        _ ≤ K * (B - inner ℝ (v i s) w) :=
          mul_le_mul_of_nonneg_right (sum_erase_cuckerSmaleWeight_le hN hψ_bdd τ x i s)
            (by linarith [hcur s hs])
    have hexp_nonneg : 0 ≤ Real.exp (K * (s - a)) := (Real.exp_pos _).le
    calc
      K * Real.exp (K * (s - a)) * (inner ℝ (v i s) w - B) +
          Real.exp (K * (s - a)) *
            ∑ l ∈ Finset.univ.erase i,
              cuckerSmaleWeight ψ τ x i l s * (inner ℝ (v l (s - τ s)) w - inner ℝ (v i s) w)
          = Real.exp (K * (s - a)) * (K * (inner ℝ (v i s) w - B) +
              ∑ l ∈ Finset.univ.erase i,
                cuckerSmaleWeight ψ τ x i l s *
                  (inner ℝ (v l (s - τ s)) w - inner ℝ (v i s) w)) := by ring
      _ ≤ Real.exp (K * (s - a)) * 0 :=
          mul_le_mul_of_nonneg_left (by linarith) hexp_nonneg
      _ = 0 := mul_zero _

/-! ### 2. Directional Velocity Window Invariance -/

/-- Upper directional velocity window invariance: for any vector $w \in \mathbb{R}^d$, reference
time $T \ge 0$, and $t \ge T - \bar{\tau}$, the inner product $\langle v_i(t), w \rangle$ never
exceeds its maximum over $[T - \bar{\tau}, T]$. -/
theorem inner_vel_le_dirVelWindowMax {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} {τ : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hN : 2 ≤ N) (hτBar : 0 < τBar)
    (hτ : ∀ t ≥ 0, τ t ∈ Set.Icc 0 τBar) (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    (hSol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v)
    (w : EuclideanSpace ℝ (Fin d)) {T t : ℝ} (hT : 0 ≤ T) (ht : T - τBar ≤ t) (i : Fin N) :
    inner ℝ (v i t) w ≤ dirVelWindowMax τBar v w T := by
  set M := dirVelWindowMax τBar v w T
  have hv_win : ∀ j : Fin N, ContinuousOn (v j) (Set.Icc (T - τBar) T) := fun j ↦
    (hSol.continuousOn_vel j).mono fun s hs ↦ by simp only [Set.mem_Ici]; linarith [hs.1]
  rcases le_or_gt t T with htT | htT
  · exact le_dirVelWindowMax hv_win i w ⟨ht, htT⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have huniv : (Finset.univ : Finset (Fin N)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let f : ℝ → ℝ := fun s ↦ Finset.univ.sup' huniv (fun j ↦ inner ℝ (v j s) w)
    have hf_cont : ContinuousOn f (Set.Ici (-τBar)) := by
      have heq : f = Finset.univ.sup' huniv (fun j s ↦ inner ℝ (v j s) w) := by
        ext s
        simp [f]
      rw [heq]
      exact ContinuousOn.finset_sup' huniv fun j _ ↦
        (hSol.continuousOn_vel j).inner (continuousOn_const (c := w))
    have hfT : f T < M + ε := by
      rw [Finset.sup'_lt_iff]
      intro j _
      exact (le_dirVelWindowMax hv_win j w ⟨by linarith, le_rfl⟩).trans_lt
        (lt_add_of_pos_right M hε)
    let Kε : Set ℝ := {u : ℝ | T < u ∧ ∀ s ∈ Set.Ico T u, f s < M + ε}
    have hKε_ne : Kε.Nonempty := by
      have hcont_T : ContinuousAt f T :=
        hf_cont.continuousAt (Ici_mem_nhds (by linarith))
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont_T (M + ε - f T) (by linarith)
      refine ⟨T + δ / 2, by linarith, fun s hs ↦ ?_⟩
      have hdist : dist s T < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
        linarith [hs.2]
      have hclose := hball hdist
      rw [Real.dist_eq] at hclose
      linarith [(abs_lt.mp hclose).2]
    have hnot_bdd : ¬ BddAbove Kε := by
      intro hbdd
      set S := sSup Kε
      have ⟨u₀, hu₀⟩ := hKε_ne
      have hTS : T < S := hu₀.1.trans_le (le_csSup hbdd hu₀)
      have hf_Ico : ∀ s ∈ Set.Ico T S, f s < M + ε := by
        intro s hs
        obtain ⟨u, huK, hsu⟩ := exists_lt_of_lt_csSup hKε_ne hs.2
        exact huK.2 s ⟨hs.1, hsu⟩
      have hfS_lt : f S < M + ε := by
        rw [Finset.sup'_lt_iff]
        intro j _
        have hanti := antitoneOn_exp_mul_inner_vel_sub hN hτBar hψ_pos hψ_bdd hSol w j hT
          (b := S) (B := M + ε)
          (fun s hs l ↦ by
            have hs0 : 0 ≤ s := by linarith [hs.1]
            have hτs := hτ s hs0
            rcases le_or_gt (s - τ s) T with hle | hgt
            · exact (le_dirVelWindowMax hv_win l w ⟨by linarith [hs.1, hτs.2], hle⟩).trans
                (by linarith)
            · have hlt := hf_Ico (s - τ s) ⟨hgt.le, by linarith [hs.2, hτs.1]⟩
              exact ((Finset.le_sup' (f := fun k ↦ inner ℝ (v k (s - τ s)) w)
                (Finset.mem_univ l)).trans hlt.le))
          (fun s hs ↦ ((Finset.le_sup' (f := fun k ↦ inner ℝ (v k s) w)
            (Finset.mem_univ j)).trans (hf_Ico s ⟨hs.1.le, hs.2⟩).le))
        have hST := hanti ⟨le_rfl, hTS.le⟩ ⟨hTS.le, le_rfl⟩ hTS.le
        have hjT : inner ℝ (v j T) w ≤ M := le_dirVelWindowMax hv_win j w ⟨by linarith, le_rfl⟩
        have hrhs : Real.exp (influenceSupNorm ψ * (T - T)) *
            (inner ℝ (v j T) w - (M + ε)) < 0 := by
          rw [sub_self, mul_zero, Real.exp_zero, one_mul]
          linarith
        have hlhs : Real.exp (influenceSupNorm ψ * (S - T)) *
            (inner ℝ (v j S) w - (M + ε)) < 0 := hST.trans_lt hrhs
        have hneg : inner ℝ (v j S) w - (M + ε) < 0 := by
          nlinarith [Real.exp_pos (influenceSupNorm ψ * (S - T))]
        linarith
      have hcont_S : ContinuousAt f S :=
        hf_cont.continuousAt (Ici_mem_nhds (by linarith))
      obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp hcont_S (M + ε - f S) (by linarith)
      have hmem : S + η / 2 ∈ Kε := by
        refine ⟨by linarith, fun s hs ↦ ?_⟩
        rcases lt_or_ge s S with hsS | hsS
        · exact hf_Ico s ⟨hs.1, hsS⟩
        · have hdist : dist s S < η := by
            rw [Real.dist_eq, abs_of_nonneg (by linarith)]
            linarith [hs.2]
          have hclose := hball hdist
          rw [Real.dist_eq] at hclose
          linarith [(abs_lt.mp hclose).2]
      linarith [le_csSup hbdd hmem]
    have hex : ∃ u ∈ Kε, t < u := by
      by_contra hno
      push Not at hno
      exact hnot_bdd ⟨t, hno⟩
    obtain ⟨u, huK, htu⟩ := hex
    have hft : f t < M + ε := huK.2 t ⟨htT.le, htu⟩
    exact (Finset.le_sup' (f := fun k ↦ inner ℝ (v k t) w) (Finset.mem_univ i)).trans hft.le

/-- Lower directional velocity window invariance: for any vector $w \in \mathbb{R}^d$, reference
time $T \ge 0$, and $t \ge T - \bar{\tau}$, the inner product $\langle v_i(t), w \rangle$ remains
at least its minimum over $[T - \bar{\tau}, T]$. -/
theorem dirVelWindowMin_le_inner_vel {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} {τ : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hN : 2 ≤ N) (hτBar : 0 < τBar)
    (hτ : ∀ t ≥ 0, τ t ∈ Set.Icc 0 τBar) (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    (hSol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v)
    (w : EuclideanSpace ℝ (Fin d)) {T t : ℝ} (hT : 0 ≤ T) (ht : T - τBar ≤ t) (i : Fin N) :
    dirVelWindowMin τBar v w T ≤ inner ℝ (v i t) w := by
  have h := inner_vel_le_dirVelWindowMax hN hτBar hτ hψ_pos hψ_bdd hSol (-w) hT ht i
  rw [inner_neg_right, dirVelWindowMax_neg] at h
  linarith

/-- Two-sided directional velocity window invariance on $[T - \bar{\tau}, \infty)$ for $T \ge 0$. -/
theorem dirVelWindowMin_le_inner_and_le_dirVelWindowMax {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ}
    {τ : ℝ → ℝ} {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hN : 2 ≤ N) (hτBar : 0 < τBar)
    (hτ : ∀ t ≥ 0, τ t ∈ Set.Icc 0 τBar) (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    (hSol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v)
    (w : EuclideanSpace ℝ (Fin d)) {T t : ℝ} (hT : 0 ≤ T) (ht : T - τBar ≤ t) (i : Fin N) :
    dirVelWindowMin τBar v w T ≤ inner ℝ (v i t) w ∧
      inner ℝ (v i t) w ≤ dirVelWindowMax τBar v w T :=
  ⟨dirVelWindowMin_le_inner_vel hN hτBar hτ hψ_pos hψ_bdd hSol w hT ht i,
    inner_vel_le_dirVelWindowMax hN hτBar hτ hψ_pos hψ_bdd hSol w hT ht i⟩

/-! ### 3. Stepwise Velocity Diameter Monotonicity -/

/-- One-step monotonicity $D_{n + 1} \le D_n$ of the stepwise velocity diameter along a delayed
Cucker–Smale trajectory. -/
theorem velStepDiameter_succ_le {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} {τ : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hN : 2 ≤ N) (hτBar : 0 < τBar)
    (hτ : ∀ t ≥ 0, τ t ∈ Set.Icc 0 τBar) (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    (hSol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v) (n : ℕ) :
    velStepDiameter τBar v (n + 1) ≤ velStepDiameter τBar v n := by
  obtain ⟨i, j, t₁, ht₁, t₂, ht₂, heq⟩ :=
    exists_eq_velStepDiameter (by omega : 1 ≤ N) hτBar.le hSol.continuousOn_vel (n + 1)
  rw [← heq]
  rcases eq_or_lt_of_le (norm_nonneg (v i t₁ - v j t₂)) with hzero | hpos
  · rw [← hzero]
    exact velStepDiameter_nonneg τBar v n
  · obtain ⟨w, hw, hinner⟩ := exists_unit_inner_eq_norm hpos
    have hT : 0 ≤ (n : ℝ) * τBar := mul_nonneg (Nat.cast_nonneg n) hτBar.le
    have hlo₁ : (n : ℝ) * τBar - τBar ≤ t₁ := by
      have hcast : ((n + 1 : ℕ) : ℝ) * τBar - τBar = (n : ℝ) * τBar := by push_cast; ring
      linarith [ht₁.1, hcast]
    have hlo₂ : (n : ℝ) * τBar - τBar ≤ t₂ := by
      have hcast : ((n + 1 : ℕ) : ℝ) * τBar - τBar = (n : ℝ) * τBar := by push_cast; ring
      linarith [ht₂.1, hcast]
    have hmax := inner_vel_le_dirVelWindowMax hN hτBar hτ hψ_pos hψ_bdd hSol w hT hlo₁ i
    have hmin := dirVelWindowMin_le_inner_vel hN hτBar hτ hψ_pos hψ_bdd hSol w hT hlo₂ j
    have hspread := dirVelWindowMax_sub_dirVelWindowMin_le_velStepDiameter
      (by omega : 1 ≤ N) hτBar.le hw hSol.continuousOn_vel n
    rw [← hinner, inner_sub_left]
    linarith

/-- Antitonicity $D_n \le D_m$ for $m \le n$ of the stepwise velocity diameter sequence. -/
theorem velStepDiameter_antitone {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} {τ : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hN : 2 ≤ N) (hτBar : 0 < τBar)
    (hτ : ∀ t ≥ 0, τ t ∈ Set.Icc 0 τBar) (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    (hSol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v) {m n : ℕ} (hmn : m ≤ n) :
    velStepDiameter τBar v n ≤ velStepDiameter τBar v m :=
  antitone_nat_of_succ_le (velStepDiameter_succ_le hN hτBar hτ hψ_pos hψ_bdd hSol) hmn

/-! ### 4. Uniform Velocity Norm and Delayed Spatial Distance Bounds -/

/-- Uniform velocity norm bound $\|v_i(t)\| \le R_V^0$ for all $t \ge -\bar{\tau}$ and all
particles $i$. -/
theorem norm_vel_le_initVelRadius {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} {τ : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hN : 2 ≤ N) (hτBar : 0 < τBar)
    (hτ : ∀ t ≥ 0, τ t ∈ Set.Icc 0 τBar) (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    (hSol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v) {t : ℝ} (ht : -τBar ≤ t) (i : Fin N) :
    ‖v i t‖ ≤ initVelRadius τBar v := by
  rcases eq_or_lt_of_le (norm_nonneg (v i t)) with hzero | hpos
  · rw [← hzero]
    exact initVelRadius_nonneg τBar v
  · obtain ⟨w, hw, hinner⟩ := exists_unit_inner_eq_norm hpos
    have hmax := inner_vel_le_dirVelWindowMax hN hτBar hτ hψ_pos hψ_bdd hSol w
      (le_rfl : (0 : ℝ) ≤ 0) (by linarith : 0 - τBar ≤ t) i
    have hwin : dirVelWindowMax τBar v w 0 ≤ initVelRadius τBar v := by
      refine dirVelWindowMax_le (by omega : 1 ≤ N) hτBar.le fun j s hs ↦ ?_
      have hs0 : s ∈ Set.Icc (-τBar) 0 := ⟨by linarith [hs.1], hs.2⟩
      calc
        inner ℝ (v j s) w ≤ ‖v j s‖ * ‖w‖ := real_inner_le_norm _ _
        _ = ‖v j s‖ := by rw [hw, mul_one]
        _ ≤ initVelRadius τBar v :=
          norm_le_initVelRadius (fun k ↦ (hSol.continuousOn_vel k).mono Set.Icc_subset_Ici_self)
            j hs0
    rw [← hinner]
    exact hmax.trans hwin

private lemma norm_pos_sub_le_mul_initVelRadius {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} {τ : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hN : 2 ≤ N) (hτBar : 0 < τBar)
    (hτ : ∀ t ≥ 0, τ t ∈ Set.Icc 0 τBar) (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    (hSol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (k : Fin N) : ‖x k b - x k a‖ ≤ (b - a) * initVelRadius τBar v := by
  have hsub : Set.Icc a b ⊆ Set.Ici (-τBar) := fun s hs ↦ by
    simp only [Set.mem_Ici]; linarith [hs.1]
  have hcont_x : ContinuousOn (x k) (Set.Icc a b) := (hSol.continuousOn_pos k).mono hsub
  have hcont_v : ContinuousOn (v k) (Set.Icc a b) := (hSol.continuousOn_vel k).mono hsub
  have hint : IntervalIntegrable (v k) MeasureTheory.volume a b :=
    hcont_v.intervalIntegrable_of_Icc hab
  have hftc : ∫ s in a..b, v k s = x k b - x k a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont_x
      (fun s hs ↦ hSol.hasDerivAt_pos k (lt_of_le_of_lt ha hs.1)) hint
  rw [← hftc]
  have hbound : ‖∫ s in a..b, v k s‖ ≤ initVelRadius τBar v * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
      rw [Set.uIoc_of_le hab] at hs
      exact norm_vel_le_initVelRadius hN hτBar hτ hψ_pos hψ_bdd hSol
        (by linarith [hs.1] : -τBar ≤ s) k
  rw [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm] at hbound
  exact hbound

private lemma norm_pos_sub_le_step_bound {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} {τ : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hN : 2 ≤ N) (hτBar : 0 < τBar)
    (hτ : ∀ t ≥ 0, τ t ∈ Set.Icc 0 τBar) (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    (hSol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v) {a b : ℝ} (ha : -τBar ≤ a) (hab : a ≤ b)
    (hba : b - a ≤ τBar) (k : Fin N) :
    ‖x k b - x k a‖ ≤ τBar * initVelRadius τBar v + 2 * initPosBound τBar x := by
  have hx_init : ∀ j : Fin N, ContinuousOn (x j) (Set.Icc (-τBar) 0) := fun j ↦
    (hSol.continuousOn_pos j).mono Set.Icc_subset_Ici_self
  have hR0 : 0 ≤ initVelRadius τBar v := initVelRadius_nonneg τBar v
  have hM0 : 0 ≤ initPosBound τBar x := initPosBound_nonneg τBar x
  rcases le_or_gt 0 a with ha0 | ha_neg
  · have h1 := norm_pos_sub_le_mul_initVelRadius hN hτBar hτ hψ_pos hψ_bdd hSol ha0 hab k
    have h2 : (b - a) * initVelRadius τBar v ≤ τBar * initVelRadius τBar v :=
      mul_le_mul_of_nonneg_right hba hR0
    linarith
  · rcases le_or_gt b 0 with hb0 | hb_pos
    · have hna : ‖x k a‖ ≤ initPosBound τBar x := norm_le_initPosBound hx_init k ⟨ha, ha_neg.le⟩
      have hnb : ‖x k b‖ ≤ initPosBound τBar x := norm_le_initPosBound hx_init k ⟨ha.trans hab, hb0⟩
      have htri : ‖x k b - x k a‖ ≤ ‖x k b‖ + ‖x k a‖ := norm_sub_le _ _
      have htau_nonneg : 0 ≤ τBar * initVelRadius τBar v := mul_nonneg hτBar.le hR0
      linarith
    · have h1 := norm_pos_sub_le_mul_initVelRadius hN hτBar hτ hψ_pos hψ_bdd hSol
        (le_rfl : (0 : ℝ) ≤ 0) hb_pos.le k
      have hb_le : b - 0 ≤ τBar := by linarith
      have h2 : (b - 0) * initVelRadius τBar v ≤ τBar * initVelRadius τBar v :=
        mul_le_mul_of_nonneg_right hb_le hR0
      have hn0 : ‖x k 0‖ ≤ initPosBound τBar x :=
        norm_le_initPosBound hx_init k ⟨by linarith, le_rfl⟩
      have hna : ‖x k a‖ ≤ initPosBound τBar x :=
        norm_le_initPosBound hx_init k ⟨ha, ha_neg.le⟩
      have htri1 : ‖x k b - x k a‖ ≤ ‖x k b - x k 0‖ + ‖x k 0 - x k a‖ :=
        norm_sub_le_norm_sub_add_norm_sub (x k b) (x k 0) (x k a)
      have htri2 : ‖x k 0 - x k a‖ ≤ ‖x k 0‖ + ‖x k a‖ := norm_sub_le _ _
      linarith

/-- Delayed spatial distance bound
$\|x_i(t - \tau(t)) - x_j(t)\| \le 2\bar{\tau} R_V^0 + 4 M_X^0 + d_X(t - \bar{\tau})$ for all
$t \ge 0$ and all particle pairs $(i, j)$. -/
theorem norm_delayed_pos_sub_le {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} {τ : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hN : 2 ≤ N) (hτBar : 0 < τBar)
    (hτ : ∀ t ≥ 0, τ t ∈ Set.Icc 0 τBar) (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    (hSol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v) {t : ℝ} (ht : 0 ≤ t) (i j : Fin N) :
    ‖x i (t - τ t) - x j t‖ ≤
      2 * τBar * initVelRadius τBar v + 4 * initPosBound τBar x + spaceDiameter x (t - τBar) := by
  have hτt := hτ t ht
  have hi := norm_pos_sub_le_step_bound hN hτBar hτ hψ_pos hψ_bdd hSol
    (a := t - τBar) (b := t - τ t) (by linarith) (by linarith [hτt.2]) (by linarith [hτt.1]) i
  have hj := norm_pos_sub_le_step_bound hN hτBar hτ hψ_pos hψ_bdd hSol
    (a := t - τBar) (b := t) (by linarith) (by linarith) (by linarith) j
  have hdiam : ‖x i (t - τBar) - x j (t - τBar)‖ ≤ spaceDiameter x (t - τBar) :=
    norm_sub_le_spaceDiameter x i j (t - τBar)
  have htri1 : ‖x i (t - τ t) - x j t‖ ≤
      ‖x i (t - τ t) - x i (t - τBar)‖ + ‖x i (t - τBar) - x j t‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have htri2 : ‖x i (t - τBar) - x j t‖ ≤
      ‖x i (t - τBar) - x j (t - τBar)‖ + ‖x j (t - τBar) - x j t‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [norm_sub_rev (x j (t - τBar)) (x j t)] at htri2
  linarith

/-- Delayed spatial distance bound
$\|x_i(t) - x_j(t - \tau(t))\| \le 2\bar{\tau} R_V^0 + 4 M_X^0 + d_X(t - \bar{\tau})$ for all
$t \ge 0$ and all particle pairs $(i, j)$. -/
theorem norm_pos_sub_delayed_le {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} {τ : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hN : 2 ≤ N) (hτBar : 0 < τBar)
    (hτ : ∀ t ≥ 0, τ t ∈ Set.Icc 0 τBar) (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    (hSol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v) {t : ℝ} (ht : 0 ≤ t) (i j : Fin N) :
    ‖x i t - x j (t - τ t)‖ ≤
      2 * τBar * initVelRadius τBar v + 4 * initPosBound τBar x + spaceDiameter x (t - τBar) := by
  rw [norm_sub_rev]
  exact norm_delayed_pos_sub_le hN hτBar hτ hψ_pos hψ_bdd hSol ht j i

/-! ### 5. Directional and Stepwise Exponential Contraction -/

/-- Upper exponential relaxation estimate for $\langle v_i(t), w \rangle$ on $[t_0, \infty)$ when
$t_0 \ge n\bar{\tau}$. -/
theorem inner_vel_le_exp_add_dirVelWindowMax {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} {τ : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hN : 2 ≤ N) (hτBar : 0 < τBar)
    (hτ : ∀ t ≥ 0, τ t ∈ Set.Icc 0 τBar) (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    (hSol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v)
    (w : EuclideanSpace ℝ (Fin d)) {n : ℕ} {t₀ t : ℝ} (ht₀ : (n : ℝ) * τBar ≤ t₀) (ht : t₀ ≤ t)
    (i : Fin N) :
    inner ℝ (v i t) w ≤
      Real.exp (-influenceSupNorm ψ * (t - t₀)) * inner ℝ (v i t₀) w +
        (1 - Real.exp (-influenceSupNorm ψ * (t - t₀))) *
          dirVelWindowMax τBar v w ((n : ℝ) * τBar) := by
  set K := influenceSupNorm ψ
  set M := dirVelWindowMax τBar v w ((n : ℝ) * τBar)
  have hn0 : 0 ≤ (n : ℝ) * τBar := mul_nonneg (Nat.cast_nonneg n) hτBar.le
  have ht₀_nonneg : 0 ≤ t₀ := hn0.trans ht₀
  have hanti := antitoneOn_exp_mul_inner_vel_sub hN hτBar hψ_pos hψ_bdd hSol w i ht₀_nonneg
    (b := t) (B := M)
    (fun s hs l ↦ by
      have hs0 : 0 ≤ s := ht₀_nonneg.trans hs.1.le
      have hτs := hτ s hs0
      exact inner_vel_le_dirVelWindowMax hN hτBar hτ hψ_pos hψ_bdd hSol w hn0
        (by linarith [hs.1, hτs.2]) l)
    (fun s hs ↦ inner_vel_le_dirVelWindowMax hN hτBar hτ hψ_pos hψ_bdd hSol w hn0
      (by linarith [hs.1]) i)
  have hle := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp only at hle
  rw [sub_self, mul_zero, Real.exp_zero, one_mul] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-K * (t - t₀))).le
  have hexp_cancel : Real.exp (-K * (t - t₀)) * Real.exp (K * (t - t₀)) = 1 := by
    rw [← Real.exp_add, show -K * (t - t₀) + K * (t - t₀) = 0 by ring, Real.exp_zero]
  rw [← mul_assoc, hexp_cancel, one_mul] at hmul
  linarith

/-- Lower exponential relaxation estimate for $\langle v_i(t), w \rangle$ on $[t_0, \infty)$ when
$t_0 \ge n\bar{\tau}$. -/
theorem exp_add_dirVelWindowMin_le_inner_vel {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} {τ : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hN : 2 ≤ N) (hτBar : 0 < τBar)
    (hτ : ∀ t ≥ 0, τ t ∈ Set.Icc 0 τBar) (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    (hSol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v)
    (w : EuclideanSpace ℝ (Fin d)) {n : ℕ} {t₀ t : ℝ} (ht₀ : (n : ℝ) * τBar ≤ t₀) (ht : t₀ ≤ t)
    (i : Fin N) :
    Real.exp (-influenceSupNorm ψ * (t - t₀)) * inner ℝ (v i t₀) w +
        (1 - Real.exp (-influenceSupNorm ψ * (t - t₀))) *
          dirVelWindowMin τBar v w ((n : ℝ) * τBar) ≤
      inner ℝ (v i t) w := by
  have h := inner_vel_le_exp_add_dirVelWindowMax hN hτBar hτ hψ_pos hψ_bdd hSol (-w) ht₀ ht i
  rw [inner_neg_right, inner_neg_right, dirVelWindowMax_neg] at h
  linarith

/-- Exponential bound on the directional velocity difference $d_V^{(ij)_w}(t)$ along a unit vector
$w$ for $t \ge t_0 \ge n\bar{\tau}$. -/
theorem dirVelDiff_le_exp_add_velStepDiameter {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} {τ : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hN : 2 ≤ N) (hτBar : 0 < τBar)
    (hτ : ∀ t ≥ 0, τ t ∈ Set.Icc 0 τBar) (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    (hSol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1) {n : ℕ} {t₀ t : ℝ} (ht₀ : (n : ℝ) * τBar ≤ t₀)
    (ht : t₀ ≤ t) (i j : Fin N) :
    dirVelDiff v i j w t ≤
      Real.exp (-influenceSupNorm ψ * (t - t₀)) * dirVelDiff v i j w t₀ +
        (1 - Real.exp (-influenceSupNorm ψ * (t - t₀))) * velStepDiameter τBar v n := by
  have hi := inner_vel_le_exp_add_dirVelWindowMax hN hτBar hτ hψ_pos hψ_bdd hSol w ht₀ ht i
  have hj := exp_add_dirVelWindowMin_le_inner_vel hN hτBar hτ hψ_pos hψ_bdd hSol w ht₀ ht j
  have hspread := dirVelWindowMax_sub_dirVelWindowMin_le_velStepDiameter
    (by omega : 1 ≤ N) hτBar.le hw hSol.continuousOn_vel n
  have hexp_le_one : Real.exp (-influenceSupNorm ψ * (t - t₀)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hK : 0 ≤ influenceSupNorm ψ := influenceSupNorm_nonneg hψ_bdd
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hspread (by linarith : 0 ≤ 1 - Real.exp _)
  rw [dirVelDiff_eq_sub, dirVelDiff_eq_sub]
  linarith

/-- Convex-combination bound $D_{n + 1} \le e^{-K\bar{\tau}} d_V(n\bar{\tau}) +
(1 - e^{-K\bar{\tau}}) D_n$ relating consecutive stepwise velocity diameters to the instantaneous
velocity diameter at $n\bar{\tau}$. -/
theorem velStepDiameter_succ_le_exp_velocityDiameter_add {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ}
    {τ : ℝ → ℝ} {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hN : 2 ≤ N) (hτBar : 0 < τBar)
    (hτ : ∀ t ≥ 0, τ t ∈ Set.Icc 0 τBar) (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    (hSol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v) (n : ℕ) :
    velStepDiameter τBar v (n + 1) ≤
      Real.exp (-influenceSupNorm ψ * τBar) * velocityDiameter v ((n : ℝ) * τBar) +
        (1 - Real.exp (-influenceSupNorm ψ * τBar)) * velStepDiameter τBar v n := by
  set K := influenceSupNorm ψ
  have hK : 0 ≤ K := influenceSupNorm_nonneg hψ_bdd
  have hexp_le_one : Real.exp (-K * τBar) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  obtain ⟨i, j, t₁, ht₁, t₂, ht₂, heq⟩ :=
    exists_eq_velStepDiameter (by omega : 1 ≤ N) hτBar.le hSol.continuousOn_vel (n + 1)
  rw [← heq]
  rcases eq_or_lt_of_le (norm_nonneg (v i t₁ - v j t₂)) with hzero | hpos
  · rw [← hzero]
    have hdv_nonneg : 0 ≤ velocityDiameter v ((n : ℝ) * τBar) := velocityDiameter_nonneg _ _
    have hDn_nonneg : 0 ≤ velStepDiameter τBar v n := velStepDiameter_nonneg _ _ _
    have hexp_pos : 0 ≤ Real.exp (-K * τBar) := (Real.exp_pos _).le
    nlinarith
  · obtain ⟨w, hw, hinner⟩ := exists_unit_inner_eq_norm hpos
    set T := (n : ℝ) * τBar
    set M := dirVelWindowMax τBar v w T
    set m := dirVelWindowMin τBar v w T
    have ht₁_lo : T ≤ t₁ := by
      have hcast : ((n + 1 : ℕ) : ℝ) * τBar - τBar = T := by push_cast; ring
      linarith [ht₁.1, hcast]
    have ht₁_hi : t₁ - T ≤ τBar := by
      have hcast : ((n + 1 : ℕ) : ℝ) * τBar = T + τBar := by push_cast; ring
      linarith [ht₁.2, hcast]
    have ht₂_lo : T ≤ t₂ := by
      have hcast : ((n + 1 : ℕ) : ℝ) * τBar - τBar = T := by push_cast; ring
      linarith [ht₂.1, hcast]
    have ht₂_hi : t₂ - T ≤ τBar := by
      have hcast : ((n + 1 : ℕ) : ℝ) * τBar = T + τBar := by push_cast; ring
      linarith [ht₂.2, hcast]
    have hv_win : ∀ l : Fin N, ContinuousOn (v l) (Set.Icc (T - τBar) T) := fun l ↦
      (hSol.continuousOn_vel l).mono fun s hs ↦ by
        simp only [Set.mem_Ici]
        have hT0 : 0 ≤ T := mul_nonneg (Nat.cast_nonneg n) hτBar.le
        linarith [hs.1]
    have hiT_le_M : inner ℝ (v i T) w ≤ M := le_dirVelWindowMax hv_win i w ⟨by linarith, le_rfl⟩
    have hm_le_jT : m ≤ inner ℝ (v j T) w := dirVelWindowMin_le hv_win j w ⟨by linarith, le_rfl⟩
    have hi_step := inner_vel_le_exp_add_dirVelWindowMax hN hτBar hτ hψ_pos hψ_bdd hSol w
      (le_rfl : T ≤ T) ht₁_lo i
    have hexp₁ : Real.exp (-K * τBar) ≤ Real.exp (-K * (t₁ - T)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hi_bound : inner ℝ (v i t₁) w ≤
        Real.exp (-K * τBar) * inner ℝ (v i T) w + (1 - Real.exp (-K * τBar)) * M := by
      have hmul := mul_le_mul_of_nonpos_right hexp₁ (by linarith : inner ℝ (v i T) w - M ≤ 0)
      linarith
    have hj_step := exp_add_dirVelWindowMin_le_inner_vel hN hτBar hτ hψ_pos hψ_bdd hSol w
      (le_rfl : T ≤ T) ht₂_lo j
    have hexp₂ : Real.exp (-K * τBar) ≤ Real.exp (-K * (t₂ - T)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hj_bound : Real.exp (-K * τBar) * inner ℝ (v j T) w + (1 - Real.exp (-K * τBar)) * m ≤
        inner ℝ (v j t₂) w := by
      have hmul := mul_le_mul_of_nonneg_right hexp₂ (by linarith : 0 ≤ inner ℝ (v j T) w - m)
      linarith
    have hdv_bound : inner ℝ (v i T) w - inner ℝ (v j T) w ≤ velocityDiameter v T := by
      rw [← dirVelDiff_eq_sub]
      exact dirVelDiff_le_velocityDiameter v i j hw T
    have hspread := dirVelWindowMax_sub_dirVelWindowMin_le_velStepDiameter
      (by omega : 1 ≤ N) hτBar.le hw hSol.continuousOn_vel n
    have hmul_dv := mul_le_mul_of_nonneg_left hdv_bound (Real.exp_pos (-K * τBar)).le
    have hmul_Dn := mul_le_mul_of_nonneg_left hspread (by linarith : 0 ≤ 1 - Real.exp (-K * τBar))
    rw [← hinner, inner_sub_left]
    linarith

/-! ### 6. Lower Bounds on Interaction Influence and Weights -/

/-- Lower bound $\psi_{t - \bar{\tau}} \le \psi(\|x_i(t) - x_j(t - \tau(t))\|)$ for $t \ge 0$ when
$\psi$ is continuous. -/
theorem psiSub_le_apply_norm_pos_sub_delayed {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} {τ : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hN : 2 ≤ N) (hτBar : 0 < τBar)
    (hτ : ∀ t ≥ 0, τ t ∈ Set.Icc 0 τBar) (hψ_cont : Continuous ψ) (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    (hSol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v) {t : ℝ} (ht : 0 ≤ t) (i j : Fin N) :
    psiSub ψ τBar x v (t - τBar) ≤ ψ ‖x i t - x j (t - τ t)‖ := by
  refine psiSub_le_apply hψ_cont ⟨norm_nonneg _, ?_⟩
  have hdist := norm_pos_sub_delayed_le hN hτBar hτ hψ_pos hψ_bdd hSol ht i j
  have hrun := self_le_runningSpaceDiamMax hSol.continuousOn_pos (by linarith : -τBar ≤ t - τBar)
  linarith

/-- Lower bound $e^{K\bar{\tau}} \phi(t - \bar{\tau}) \le \psi(\|x_i(t) - x_j(t - \tau(t))\|)$ for
$t \ge 0$ when $\psi$ is continuous. -/
theorem exp_mul_flockingPhi_le_apply_norm_pos_sub_delayed {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ}
    {τ : ℝ → ℝ} {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hN : 2 ≤ N) (hτBar : 0 < τBar)
    (hτ : ∀ t ≥ 0, τ t ∈ Set.Icc 0 τBar) (hψ_cont : Continuous ψ) (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    (hSol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v) {t : ℝ} (ht : 0 ≤ t) (i j : Fin N) :
    Real.exp (influenceSupNorm ψ * τBar) * flockingPhi ψ τBar x v (t - τBar) ≤
      ψ ‖x i t - x j (t - τ t)‖ :=
  (exp_mul_flockingPhi_le_psiSub ψ τBar x v (t - τBar)).trans
    (psiSub_le_apply_norm_pos_sub_delayed hN hτBar hτ hψ_cont hψ_pos hψ_bdd hSol ht i j)

/-- Interaction weight lower bound
$e^{K\bar{\tau}} \phi(t - \bar{\tau}) / (N - 1) \le a_{ij}(t)$ for $t \ge 0$ when $\psi$ is
continuous. -/
theorem exp_mul_flockingPhi_div_le_cuckerSmaleWeight {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ}
    {τ : ℝ → ℝ} {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hN : 2 ≤ N) (hτBar : 0 < τBar)
    (hτ : ∀ t ≥ 0, τ t ∈ Set.Icc 0 τBar) (hψ_cont : Continuous ψ) (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    (hSol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v) {t : ℝ} (ht : 0 ≤ t) (i j : Fin N) :
    Real.exp (influenceSupNorm ψ * τBar) * flockingPhi ψ τBar x v (t - τBar) / ((N : ℝ) - 1) ≤
      cuckerSmaleWeight ψ τ x i j t := by
  rw [div_eq_inv_mul]
  exact le_cuckerSmaleWeight_of_le hN
    (exp_mul_flockingPhi_le_apply_norm_pos_sub_delayed hN hτBar hτ hψ_cont hψ_pos hψ_bdd hSol ht
      i j)

/-! ### 7. Three-Step Contraction with `flockingPhi` -/

private lemma integral_flockingPhi_step_le_exp {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ}
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hτBar : 0 < τBar) (hψ_cont : Continuous ψ)
    (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici (-τBar))) {n : ℕ} (hn : 2 ≤ n) :
    ∫ s in ((n : ℝ) * τBar - 2 * τBar)..((n : ℝ) * τBar - τBar), flockingPhi ψ τBar x v s ≤
      Real.exp (-2 * influenceSupNorm ψ * τBar) := by
  set a := (n : ℝ) * τBar - 2 * τBar
  set b := (n : ℝ) * τBar - τBar
  have hab : a ≤ b := by linarith
  have ha0 : 0 ≤ a := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hcont : ContinuousOn (flockingPhi ψ τBar x v) (Set.Icc a b) :=
    (continuousOn_flockingPhi hτBar.le hψ_cont hx v).mono fun s hs ↦ by
      simp only [Set.mem_Ici]; linarith [hs.1]
  calc
    ∫ s in a..b, flockingPhi ψ τBar x v s
        ≤ ∫ _s in a..b, Real.exp (-2 * influenceSupNorm ψ * τBar) / τBar :=
      intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable_of_Icc hab)
        intervalIntegrable_const fun s _ ↦ flockingPhi_le_exp_div ψ τBar x v s
    _ = (b - a) * (Real.exp (-2 * influenceSupNorm ψ * τBar) / τBar) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    _ = Real.exp (-2 * influenceSupNorm ψ * τBar) := by
      have hba : b - a = τBar := by ring
      rw [hba, mul_div_cancel₀ _ hτBar.ne']

/-- Instantaneous velocity diameter contraction at $n\bar{\tau}$ for $n \ge 2$:
$d_V(n\bar{\tau}) \le \left(1 - \int_{n\bar{\tau} - 2\bar{\tau}}^{n\bar{\tau} - \bar{\tau}}
\phi(s)\,ds\right) D_{n - 2}$. -/
theorem velocityDiameter_mul_le_one_sub_integral_flockingPhi_mul {N d : ℕ} {ψ : ℝ → ℝ}
    {τBar : ℝ} {τ : ℝ → ℝ} {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hN : 2 ≤ N)
    (hτBar : 0 < τBar) (hτ : ∀ t ≥ 0, τ t ∈ Set.Icc 0 τBar) (hψ_cont : Continuous ψ)
    (hψ_pos : ∀ r, 0 < ψ r) (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    (hSol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v) {n : ℕ} (hn : 2 ≤ n) :
    velocityDiameter v ((n : ℝ) * τBar) ≤
      (1 - ∫ s in ((n : ℝ) * τBar - 2 * τBar)..((n : ℝ) * τBar - τBar),
          flockingPhi ψ τBar x v s) *
        velStepDiameter τBar v (n - 2) := by
  set K := influenceSupNorm ψ
  set a := (n : ℝ) * τBar - 2 * τBar
  set b := (n : ℝ) * τBar - τBar
  set c := (n : ℝ) * τBar
  set I := ∫ s in a..b, flockingPhi ψ τBar x v s
  have hK : 0 ≤ K := influenceSupNorm_nonneg hψ_bdd
  have hn2_cast : ((n - 2 : ℕ) : ℝ) * τBar = a := by
    rw [Nat.cast_sub hn]; push_cast; ring
  have hn1_cast : ((n - 1 : ℕ) : ℝ) * τBar = b := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  have ha0 : 0 ≤ a := by rw [← hn2_cast]; exact mul_nonneg (Nat.cast_nonneg _) hτBar.le
  have hb_pos : 0 < b := by linarith
  have hbc : b ≤ c := by linarith
  have hI_le : I ≤ Real.exp (-2 * K * τBar) :=
    integral_flockingPhi_step_le_exp hτBar hψ_cont hSol.continuousOn_pos hn
  have hexp2_le_one : Real.exp (-2 * K * τBar) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hfactor_nonneg : 0 ≤ 1 - I := by linarith
  have hDn2_nonneg : 0 ≤ velStepDiameter τBar v (n - 2) := velStepDiameter_nonneg _ _ _
  obtain ⟨i, j, heq⟩ := exists_eq_velocityDiameter (by omega : 1 ≤ N) v c
  rw [← heq]
  rcases eq_or_lt_of_le (norm_nonneg (v i c - v j c)) with hzero | hpos
  · rw [← hzero]
    exact mul_nonneg hfactor_nonneg hDn2_nonneg
  · obtain ⟨w, hw, hinner⟩ := exists_unit_inner_eq_norm hpos
    have hdv_eq : ‖v i c - v j c‖ = dirVelDiff v i j w c := by
      rw [← hinner, dirVelDiff_def]
    rw [hdv_eq]
    by_cases hCase : ∃ t₀ ∈ Set.Icc a c, dirVelDiff v i j w t₀ < 0
    · obtain ⟨t₀, ⟨hat₀, ht₀c⟩, hneg⟩ := hCase
      have hstep := dirVelDiff_le_exp_add_velStepDiameter hN hτBar hτ hψ_pos hψ_bdd hSol hw
        (n := n - 2) (by linarith [hn2_cast]) ht₀c i j
      have hexp_neg : Real.exp (-K * (c - t₀)) * dirVelDiff v i j w t₀ < 0 :=
        mul_neg_of_pos_of_neg (Real.exp_pos _) hneg
      have hexp_cmp : Real.exp (-2 * K * τBar) ≤ Real.exp (-K * (c - t₀)) := by
        refine Real.exp_le_exp.mpr ?_
        have hct₀ : c - t₀ ≤ 2 * τBar := by linarith
        nlinarith
      have hcoeff : 1 - Real.exp (-K * (c - t₀)) ≤ 1 - I := by linarith
      have hmul := mul_le_mul_of_nonneg_right hcoeff hDn2_nonneg
      linarith
    · push Not at hCase
      set M := dirVelWindowMax τBar v w b
      set m := dirVelWindowMin τBar v w b
      set D₁ := velStepDiameter τBar v (n - 1)
      have hMm_le : M - m ≤ D₁ := by
        have h := dirVelWindowMax_sub_dirVelWindowMin_le_velStepDiameter
          (by omega : 1 ≤ N) hτBar.le hw hSol.continuousOn_vel (n - 1)
        rwa [hn1_cast] at h
      let φshift : ℝ → ℝ := fun u ↦ flockingPhi ψ τBar x v (u - τBar)
      have hφ_Ioi : ContinuousOn φshift (Set.Ioi 0) :=
        (continuousOn_flockingPhi hτBar.le hψ_cont hSol.continuousOn_pos v).comp
          (continuous_id.sub continuous_const).continuousOn
          fun u (hu : 0 < u) ↦ by simp only [Set.mem_Ici]; linarith
      have hprim_deriv : ∀ t ∈ Set.Icc b c,
          HasDerivAt (fun u ↦ ∫ s in b..u, φshift s) (φshift t) t := by
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le hb_pos ht.1
        have hint : IntervalIntegrable φshift MeasureTheory.volume b t :=
          (hφ_Ioi.mono (fun u (hu : u ∈ Set.Icc b t) ↦
            lt_of_lt_of_le hb_pos hu.1)).intervalIntegrable_of_Icc ht.1
        exact intervalIntegral.integral_hasDerivAt_right hint
          (hφ_Ioi.stronglyMeasurableAtFilter isOpen_Ioi t ht_pos)
          (hφ_Ioi.continuousAt (isOpen_Ioi.mem_nhds ht_pos))
      let H : ℝ → ℝ := fun t ↦
        Real.exp (K * t) * (dirVelDiff v i j w t - D₁) +
          Real.exp (K * c) * D₁ * ∫ u in b..t, φshift u
      have hH_cont : ContinuousOn H (Set.Icc b c) := by
        have hsub : Set.Icc b c ⊆ Set.Ici (-τBar) := fun t ht ↦ by
          simp only [Set.mem_Ici]; linarith [ht.1]
        have hcont_dv : ContinuousOn (dirVelDiff v i j w) (Set.Icc b c) := by
          rw [show dirVelDiff v i j w = fun s ↦ inner ℝ (v i s) w - inner ℝ (v j s) w from
            funext (dirVelDiff_eq_sub v i j w)]
          exact (((hSol.continuousOn_vel i).mono hsub).inner continuousOn_const).sub
            (((hSol.continuousOn_vel j).mono hsub).inner continuousOn_const)
        have hcont_int : ContinuousOn (fun t ↦ ∫ u in b..t, φshift u) (Set.Icc b c) :=
          fun t ht ↦ (hprim_deriv t ht).continuousAt.continuousWithinAt
        exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          (hcont_dv.sub continuousOn_const)).add (continuousOn_const.mul hcont_int)
      have hH_anti : AntitoneOn H (Set.Icc b c) := by
        refine antitoneOn_Icc_of_hasDerivAt_nonpos hH_cont (f' := fun t ↦
          (K * Real.exp (K * t) * (dirVelDiff v i j w t - D₁) +
            Real.exp (K * t) *
              ((∑ l ∈ Finset.univ.erase i,
                  cuckerSmaleWeight ψ τ x i l t *
                    (inner ℝ (v l (t - τ t)) w - inner ℝ (v i t) w)) -
               (∑ l ∈ Finset.univ.erase j,
                  cuckerSmaleWeight ψ τ x j l t *
                    (inner ℝ (v l (t - τ t)) w - inner ℝ (v j t) w)))) +
          Real.exp (K * c) * D₁ * φshift t) ?_ ?_
        · intro t ht
          have ht_pos : 0 < t := lt_of_lt_of_le hb_pos ht.1.le
          have hd_exp : HasDerivAt (fun s ↦ Real.exp (K * s)) (K * Real.exp (K * t)) t := by
            simpa [mul_one, mul_comm] using ((hasDerivAt_id t).const_mul K).exp
          have hd_dv := (hSol.hasDerivAt_dirVelDiff i j w ht_pos).sub_const D₁
          have hd_int := (hprim_deriv t ⟨ht.1.le, ht.2.le⟩).const_mul (Real.exp (K * c) * D₁)
          exact (hd_exp.mul hd_dv).add hd_int
        · intro t ht
          have ht_pos : 0 < t := lt_of_lt_of_le hb_pos ht.1.le
          have hτt := hτ t ht_pos.le
          have hdelay_lo : b - τBar ≤ t - τ t := by linarith [ht.1, hτt.2]
          have ht_lo : b - τBar ≤ t := by linarith [ht.1]
          have hdelay_Icc : t - τ t ∈ Set.Icc a c := ⟨by linarith [ht.1, hτt.2],
            by linarith [ht.2, hτt.1]⟩
          have hd_nonneg : 0 ≤ dirVelDiff v i j w (t - τ t) := hCase (t - τ t) hdelay_Icc
          have hN_pos : (0 : ℝ) < (N : ℝ) - 1 := by
            have hcast : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
            linarith
          set α := Real.exp (K * τBar) * φshift t / ((N : ℝ) - 1)
          have hφ_pos : 0 < φshift t := flockingPhi_pos hτBar hψ_cont hψ_pos x v (t - τBar)
          have hα_nonneg : 0 ≤ α :=
            div_nonneg (mul_nonneg (Real.exp_pos _).le hφ_pos.le) hN_pos.le
          have hS₁ : ∑ l ∈ Finset.univ.erase i,
                cuckerSmaleWeight ψ τ x i l t *
                  (inner ℝ (v l (t - τ t)) w - inner ℝ (v i t) w) ≤
              α * (∑ l ∈ Finset.univ.erase i, (inner ℝ (v l (t - τ t)) w - M)) +
                K * (M - inner ℝ (v i t) w) := by
            have hsplit : ∑ l ∈ Finset.univ.erase i,
                  cuckerSmaleWeight ψ τ x i l t *
                    (inner ℝ (v l (t - τ t)) w - inner ℝ (v i t) w) =
                (∑ l ∈ Finset.univ.erase i,
                  cuckerSmaleWeight ψ τ x i l t * (inner ℝ (v l (t - τ t)) w - M)) +
                (∑ l ∈ Finset.univ.erase i,
                  cuckerSmaleWeight ψ τ x i l t * (M - inner ℝ (v i t) w)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              ring
            rw [hsplit]
            have h1 : ∑ l ∈ Finset.univ.erase i,
                  cuckerSmaleWeight ψ τ x i l t * (inner ℝ (v l (t - τ t)) w - M) ≤
                α * ∑ l ∈ Finset.univ.erase i, (inner ℝ (v l (t - τ t)) w - M) := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun l _ ↦ ?_
              have hle_M := inner_vel_le_dirVelWindowMax hN hτBar hτ hψ_pos hψ_bdd hSol w
                hb_pos.le hdelay_lo l
              have hwt := exp_mul_flockingPhi_div_le_cuckerSmaleWeight hN hτBar hτ hψ_cont
                hψ_pos hψ_bdd hSol ht_pos.le i l
              exact mul_le_mul_of_nonpos_right hwt (by linarith)
            have h2 : ∑ l ∈ Finset.univ.erase i,
                  cuckerSmaleWeight ψ τ x i l t * (M - inner ℝ (v i t) w) ≤
                K * (M - inner ℝ (v i t) w) := by
              rw [← Finset.sum_mul]
              have hi_M := inner_vel_le_dirVelWindowMax hN hτBar hτ hψ_pos hψ_bdd hSol w
                hb_pos.le ht_lo i
              exact mul_le_mul_of_nonneg_right
                (sum_erase_cuckerSmaleWeight_le hN hψ_bdd τ x i t) (by linarith)
            linarith
          have hS₂ : -(∑ l ∈ Finset.univ.erase j,
                cuckerSmaleWeight ψ τ x j l t *
                  (inner ℝ (v l (t - τ t)) w - inner ℝ (v j t) w)) ≤
              K * (inner ℝ (v j t) w - m) +
                α * (∑ l ∈ Finset.univ.erase j, (m - inner ℝ (v l (t - τ t)) w)) := by
            have hsplit : -(∑ l ∈ Finset.univ.erase j,
                  cuckerSmaleWeight ψ τ x j l t *
                    (inner ℝ (v l (t - τ t)) w - inner ℝ (v j t) w)) =
                (∑ l ∈ Finset.univ.erase j,
                  cuckerSmaleWeight ψ τ x j l t * (inner ℝ (v j t) w - m)) +
                (∑ l ∈ Finset.univ.erase j,
                  cuckerSmaleWeight ψ τ x j l t * (m - inner ℝ (v l (t - τ t)) w)) := by
              rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              ring
            rw [hsplit]
            have h1 : ∑ l ∈ Finset.univ.erase j,
                  cuckerSmaleWeight ψ τ x j l t * (inner ℝ (v j t) w - m) ≤
                K * (inner ℝ (v j t) w - m) := by
              rw [← Finset.sum_mul]
              have hj_m := dirVelWindowMin_le_inner_vel hN hτBar hτ hψ_pos hψ_bdd hSol w
                hb_pos.le ht_lo j
              exact mul_le_mul_of_nonneg_right
                (sum_erase_cuckerSmaleWeight_le hN hψ_bdd τ x j t) (by linarith)
            have h2 : ∑ l ∈ Finset.univ.erase j,
                  cuckerSmaleWeight ψ τ x j l t * (m - inner ℝ (v l (t - τ t)) w) ≤
                α * ∑ l ∈ Finset.univ.erase j, (m - inner ℝ (v l (t - τ t)) w) := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun l _ ↦ ?_
              have hle_m := dirVelWindowMin_le_inner_vel hN hτBar hτ hψ_pos hψ_bdd hSol w
                hb_pos.le hdelay_lo l
              have hwt := exp_mul_flockingPhi_div_le_cuckerSmaleWeight hN hτBar hτ hψ_cont
                hψ_pos hψ_bdd hSol ht_pos.le j l
              exact mul_le_mul_of_nonpos_right hwt (by linarith)
            linarith
          have hsum_id : (∑ l ∈ Finset.univ.erase i, (inner ℝ (v l (t - τ t)) w - M)) +
              (∑ l ∈ Finset.univ.erase j, (m - inner ℝ (v l (t - τ t)) w)) =
              ((N : ℝ) - 1) * (m - M) - dirVelDiff v i j w (t - τ t) := by
            rw [Finset.sum_erase_eq_sub (Finset.mem_univ i),
              Finset.sum_erase_eq_sub (Finset.mem_univ j), dirVelDiff_eq_sub]
            have hcomb : (∑ l : Fin N, (inner ℝ (v l (t - τ t)) w - M)) +
                (∑ l : Fin N, (m - inner ℝ (v l (t - τ t)) w)) = (N : ℝ) * (m - M) := by
              rw [← Finset.sum_add_distrib]
              have hcongr : (∑ l : Fin N, ((inner ℝ (v l (t - τ t)) w - M) +
                  (m - inner ℝ (v l (t - τ t)) w))) = ∑ _l : Fin N, (m - M) :=
                Finset.sum_congr rfl fun _ _ ↦ by ring
              rw [hcongr, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            linarith
          have hα_term : α * (((N : ℝ) - 1) * (m - M) - dirVelDiff v i j w (t - τ t)) ≤
              Real.exp (K * τBar) * φshift t * (m - M) := by
            calc
              α * (((N : ℝ) - 1) * (m - M) - dirVelDiff v i j w (t - τ t))
                  ≤ α * (((N : ℝ) - 1) * (m - M)) :=
                mul_le_mul_of_nonneg_left (by linarith) hα_nonneg
              _ = Real.exp (K * τBar) * φshift t * (m - M) := by
                dsimp only [α]
                rw [div_mul_eq_mul_div, mul_comm (Real.exp (K * τBar) * φshift t),
                  mul_assoc ((N : ℝ) - 1), mul_div_cancel_left₀ _ hN_pos.ne', mul_comm]
          have hcoeff_nonneg : 0 ≤ K - Real.exp (K * τBar) * φshift t := by
            linarith [exp_mul_flockingPhi_le_influenceSupNorm hτBar.le hψ_cont hψ_bdd x v
              (t - τBar)]
          have hderiv_dv : (∑ l ∈ Finset.univ.erase i,
                cuckerSmaleWeight ψ τ x i l t *
                  (inner ℝ (v l (t - τ t)) w - inner ℝ (v i t) w)) -
              (∑ l ∈ Finset.univ.erase j,
                cuckerSmaleWeight ψ τ x j l t *
                  (inner ℝ (v l (t - τ t)) w - inner ℝ (v j t) w)) ≤
              (K - Real.exp (K * τBar) * φshift t) * D₁ - K * dirVelDiff v i j w t := by
            have hstep1 : (∑ l ∈ Finset.univ.erase i,
                  cuckerSmaleWeight ψ τ x i l t *
                    (inner ℝ (v l (t - τ t)) w - inner ℝ (v i t) w)) -
                (∑ l ∈ Finset.univ.erase j,
                  cuckerSmaleWeight ψ τ x j l t *
                    (inner ℝ (v l (t - τ t)) w - inner ℝ (v j t) w)) ≤
                (K - Real.exp (K * τBar) * φshift t) * (M - m) - K * dirVelDiff v i j w t := by
              rw [dirVelDiff_eq_sub]
              linarith [hS₁, hS₂, congrArg (α * ·) hsum_id, hα_term]
            have hstep2 := mul_le_mul_of_nonneg_left hMm_le hcoeff_nonneg
            linarith
          have hmul_exp := mul_le_mul_of_nonneg_left hderiv_dv (Real.exp_pos (K * t)).le
          have hexp_ge : Real.exp (K * c) ≤ Real.exp (K * t) * Real.exp (K * τBar) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have htc : c ≤ t + τBar := by linarith [ht.1]
            nlinarith
          have hD₁_nonneg : 0 ≤ D₁ := velStepDiameter_nonneg _ _ _
          have hexp_prod : Real.exp (K * c) * D₁ * φshift t ≤
              Real.exp (K * t) * Real.exp (K * τBar) * φshift t * D₁ := by
            have h1 := mul_le_mul_of_nonneg_right hexp_ge (mul_nonneg hD₁_nonneg hφ_pos.le)
            linarith
          linarith
      have hHc_le_Hb : H c ≤ H b := hH_anti ⟨le_rfl, hbc⟩ ⟨hbc, le_rfl⟩ hbc
      have hHb_nonpos : H b ≤ 0 := by
        have hdv_b : dirVelDiff v i j w b ≤ D₁ := by
          refine dirVelDiff_le_velStepDiameter hτBar.le hSol.continuousOn_vel i j hw ?_
          rw [hn1_cast]
          exact ⟨by linarith, le_rfl⟩
        have hint_zero : ∫ u in b..b, φshift u = 0 := intervalIntegral.integral_same
        dsimp only [H]
        rw [hint_zero, mul_zero, add_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
      have hHc_nonpos : H c ≤ 0 := hHc_le_Hb.trans hHb_nonpos
      have hshift_eq : ∫ u in b..c, φshift u = I := by
        have hcomp := intervalIntegral.integral_comp_sub_right (flockingPhi ψ τBar x v) τBar
          (a := b) (b := c)
        have hba : b - τBar = a := by ring
        have hcb : c - τBar = b := by ring
        rw [hba, hcb] at hcomp
        exact hcomp
      dsimp only [H] at hHc_nonpos
      rw [hshift_eq] at hHc_nonpos
      have hfact : Real.exp (K * c) * (dirVelDiff v i j w c - (1 - I) * D₁) ≤ 0 := by
        linarith
      have hdv_le_D₁ : dirVelDiff v i j w c ≤ (1 - I) * D₁ := by
        nlinarith [Real.exp_pos (K * c)]
      have hD₁_le_Dn2 : D₁ ≤ velStepDiameter τBar v (n - 2) :=
        velStepDiameter_antitone hN hτBar hτ hψ_pos hψ_bdd hSol (by omega : n - 2 ≤ n - 1)
      exact hdv_le_D₁.trans (mul_le_mul_of_nonneg_left hD₁_le_Dn2 hfactor_nonneg)

/-- Three-step velocity diameter contraction for $n \ge 2$:
$D_{n + 1} \le \left(1 - e^{-K\bar{\tau}}
\int_{n\bar{\tau} - 2\bar{\tau}}^{n\bar{\tau} - \bar{\tau}} \phi(s)\,ds\right) D_{n - 2}$. -/
theorem velStepDiameter_succ_le_one_sub_exp_mul_integral_flockingPhi_mul {N d : ℕ} {ψ : ℝ → ℝ}
    {τBar : ℝ} {τ : ℝ → ℝ} {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hN : 2 ≤ N)
    (hτBar : 0 < τBar) (hτ : ∀ t ≥ 0, τ t ∈ Set.Icc 0 τBar) (hψ_cont : Continuous ψ)
    (hψ_pos : ∀ r, 0 < ψ r) (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    (hSol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v) {n : ℕ} (hn : 2 ≤ n) :
    velStepDiameter τBar v (n + 1) ≤
      (1 - Real.exp (-influenceSupNorm ψ * τBar) *
          ∫ s in ((n : ℝ) * τBar - 2 * τBar)..((n : ℝ) * τBar - τBar),
            flockingPhi ψ τBar x v s) *
        velStepDiameter τBar v (n - 2) := by
  set K := influenceSupNorm ψ
  set I := ∫ s in ((n : ℝ) * τBar - 2 * τBar)..((n : ℝ) * τBar - τBar), flockingPhi ψ τBar x v s
  have h1 := velStepDiameter_succ_le_exp_velocityDiameter_add hN hτBar hτ hψ_pos hψ_bdd hSol n
  have hdv := velocityDiameter_mul_le_one_sub_integral_flockingPhi_mul hN hτBar hτ hψ_cont
    hψ_pos hψ_bdd hSol hn
  have hDn := velStepDiameter_antitone hN hτBar hτ hψ_pos hψ_bdd hSol (by omega : n - 2 ≤ n)
  have hexp_le_one : Real.exp (-K * τBar) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hK : 0 ≤ K := influenceSupNorm_nonneg hψ_bdd
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left hdv (Real.exp_pos (-K * τBar)).le
  have h3 := mul_le_mul_of_nonneg_left hDn (by linarith : 0 ≤ 1 - Real.exp (-K * τBar))
  linarith

end Papers.arxiv_2206_11770
