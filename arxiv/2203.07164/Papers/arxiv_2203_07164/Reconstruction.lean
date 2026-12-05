/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanin Al Jebawy, Abdellatif Elbadia, Faouzi
   Triki, "Inverse moving point source problem for the wave equation", arXiv:2203.07164,
   https://arxiv.org/abs/2203.07164, DOI: https://doi.org/10.1088/1361-6420/ac9999. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07164.ObservationMatrix
public import Papers.arxiv_2203_07164.RetardedODE

/-!
# Six-Point Boundary Reconstruction and Uniqueness of Moving Point Sources

This module formalizes Section 3 of `arXiv:2203.07164`, reconstructing a subsonic
moving point source trajectory $b : [0, T] \to D \subset \overline{D} \subset \Omega$ from boundary
observations $\phi(x_i, t)$ ($i = 1, \dots, 6$, $t \in [0, T_{\mathrm{obs}}]$) at six boundary
points $\{x_i\}_{1 \le i \le 6} \subset \partial\Omega$ whose difference matrix $X$ is invertible.

Following Steps 1–5 of Section 3:
1. Wavefront arrival times $t_{x_i} = \sup \{t \in (0, T_{\mathrm{obs}}) \mid \phi(x_i, t) = 0\}$
   recover $\|x_i - b(0)\| = c t_{x_i}$.
2. Solving the linear ODE `\eqref{ODE}` uniquely determines the retarded time $r(x_i, \cdot)$ on
   $[t_{x_i}, T_{x_i}]$.
3. For each emission time $\tau \in [0, T]$, strict monotonicity and continuity of $r(x_i, \cdot)$
   yield a unique $t_{i, \tau} \in [t_{x_i}, T_{x_i}]$ solving $r(x_i, t_{i, \tau}) = \tau$, namely
   $t_{i, \tau} = \tau + \|x_i - b(\tau)\| / c$.
4. Subtracting the six spherical equations eliminates $\|b(\tau)\|^2$ and yields
   $b(\tau) = \frac{1}{2} X^{-1} A$, uniquely determining $\{b(\tau) \mid \tau \in [0, T]\}$
   (Theorem 3.1, ).

## Main declarations

* `Papers.arxiv_2203_07164.arrivalTimeMap_mem_Icc_exitArrivalTime`,
  `Papers.arxiv_2203_07164.arrivalTimeMap_mem_Ioo_exitArrivalTime`,
  `Papers.arxiv_2203_07164.arrivalTimeMap_mem_Icc_obsHorizon`:
  containment of the emission-to-arrival time $t_{i, \tau} = \tau + \|x_i - b(\tau)\| / c$ in
  $[t_{x_i}, T_{x_i}]$, $(t_{x_i}, T_{x_i})$, and $[\tau, T_{\mathrm{obs}}]$.
* `Papers.arxiv_2203_07164.existsUnique_retardedTime_eq_of_mem_Icc`,
  `Papers.arxiv_2203_07164.existsUnique_retardedTime_eq_of_mem_Ioo`:
  Steps 3–4 unique inversion of $r(x_i, t_{i, \tau}) = \tau$ for $\tau \in [0, T]$ and
  $\tau \in (0, T)$.
* `Papers.arxiv_2203_07164.eq_reconstructPoint_of_retardedTime_eq`,
  `Papers.arxiv_2203_07164.eq_reconstructPoint_arrivalTimeMap`,
  `Papers.arxiv_2203_07164.eq_reconstructPoint_of_isRetardedODESolOn`:
  Step 5 algebraic trajectory recovery $b(\tau) = \frac{1}{2} X^{-1} A$ from inverted retarded
  times and ODE solutions.
* `Papers.arxiv_2203_07164.trajectory_eqOn_of_movingSourceField_eqOn`,
  `Papers.arxiv_2203_07164.trajectory_eqOn_of_movingSourceField_obsHorizon_eqOn`,
  `Papers.arxiv_2203_07164.trajectory_eqOn_of_waveOpDist_eq`:
  Theorem 3.1 uniqueness of $\{b(t) \mid t \in [0, T]\}$ from six boundary
  observations on $[0, T_{\mathrm{obs}}]$, both for horizon-$T$ and horizon-$T_{\mathrm{obs}}$
  trajectories and bridged directly from causal distributional solutions of `\eqref{phi}`.

## Source correspondence

* `main.tex` (`arXiv:2203.07164`):
  * Section 3, lines 292–364: Steps 1–5 (`arrivalTimeMap_mem_Ioo_exitArrivalTime`,
    `existsUnique_retardedTime_eq_of_mem_Ioo`, `eq_reconstructPoint_of_retardedTime_eq`,
    `eq_reconstructPoint_of_isRetardedODESolOn`).
  * Theorem 3.1 (, lines 366–368):
    `trajectory_eqOn_of_movingSourceField_eqOn`,
    `trajectory_eqOn_of_movingSourceField_obsHorizon_eqOn`,
    `trajectory_eqOn_of_waveOpDist_eq`.

## Formalization Notes

None in Section 3 (all identities hold with the corrected `4π` prefactor in `\eqref{sln}`; see
`README.md#formalization-notes`).
-/

public section

noncomputable section

open Complex Distribution LienardWiechert Metric Set TauCeti TopologicalSpace WithLp
open scoped Distributions NNReal

namespace Papers.arxiv_2203_07164

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Spacetime3" => PaperLib.Spacetime 3

section StepFourAndFive

variable {Ω D : Set E3} {S c c₀ lam : ℝ} {b : ℝ → E3} {x : E3}

private lemma lip_tangentExtend (hS : 0 < S) (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S))
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) :
    LipschitzWith ⟨c₀, nonneg_of_norm_derivWithin_le hS.le hderiv⟩ (tangentExtendIcc 0 S b) :=
  lipschitzWith_tangentExtendIcc hS (nonneg_of_norm_derivWithin_le hS.le hderiv) hb_c1 hderiv

/-- For a subsonic trajectory on `[0, S]`, `arrivalTimeMap c b x τ` lies in
`[‖x - b 0‖ / c, exitArrivalTime c b S x]` whenever `τ ∈ [0, S]`. -/
theorem arrivalTimeMap_mem_Icc_exitArrivalTime {τ : ℝ} (hS : 0 < S) (hc : 0 < c) (hc₀c : c₀ < c)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S))
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (hτ : τ ∈ Set.Icc 0 S) :
    arrivalTimeMap c b x τ ∈ Set.Icc (‖x - b 0‖ / c) (exitArrivalTime c b S x) := by
  have hmono := (strictMono_arrivalTimeMap hc (lip_tangentExtend hS hb_c1 hderiv) hc₀c x).monotone
  have h0 := hmono hτ.1
  have h1 := hmono hτ.2
  rw [arrivalTimeMap_zero, eqOn_tangentExtendIcc 0 S b ⟨le_rfl, hS.le⟩, arrivalTimeMap_apply,
    eqOn_tangentExtendIcc 0 S b hτ] at h0
  rw [arrivalTimeMap_apply, arrivalTimeMap_apply, eqOn_tangentExtendIcc 0 S b hτ,
    eqOn_tangentExtendIcc 0 S b ⟨hS.le, le_rfl⟩] at h1
  rw [Set.mem_Icc, arrivalTimeMap_apply, exitArrivalTime_apply]
  exact ⟨h0, h1⟩

/-- For a subsonic trajectory on `[0, S]`, `arrivalTimeMap c b x τ` lies in the open interval
`(‖x - b 0‖ / c, exitArrivalTime c b S x)` whenever `τ ∈ (0, S)`. -/
theorem arrivalTimeMap_mem_Ioo_exitArrivalTime {τ : ℝ} (hS : 0 < S) (hc : 0 < c) (hc₀c : c₀ < c)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S))
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (hτ : τ ∈ Set.Ioo 0 S) :
    arrivalTimeMap c b x τ ∈ Set.Ioo (‖x - b 0‖ / c) (exitArrivalTime c b S x) := by
  have hsm := strictMono_arrivalTimeMap hc (lip_tangentExtend hS hb_c1 hderiv) hc₀c x
  have h0 := hsm hτ.1
  have h1 := hsm hτ.2
  rw [arrivalTimeMap_zero, eqOn_tangentExtendIcc 0 S b ⟨le_rfl, hS.le⟩, arrivalTimeMap_apply,
    eqOn_tangentExtendIcc 0 S b (Set.Ioo_subset_Icc_self hτ)] at h0
  rw [arrivalTimeMap_apply, arrivalTimeMap_apply,
    eqOn_tangentExtendIcc 0 S b (Set.Ioo_subset_Icc_self hτ),
    eqOn_tangentExtendIcc 0 S b ⟨hS.le, le_rfl⟩] at h1
  rw [Set.mem_Ioo, arrivalTimeMap_apply, exitArrivalTime_apply]
  exact ⟨h0, h1⟩

/-- For `x ∈ frontier Ω`, `τ ∈ [0, T]`, and `b τ ∈ D`, the arrival time `arrivalTimeMap c b x τ`
lies in `[τ, obsHorizon Ω D T c]`. -/
theorem arrivalTimeMap_mem_Icc_obsHorizon {T τ : ℝ} (hΩ_bdd : Bornology.IsBounded Ω)
    (hD_sub : closure D ⊆ Ω) (hc : 0 < c) (hx : x ∈ frontier Ω) (hτ : τ ∈ Set.Icc 0 T)
    (hbτ : b τ ∈ D) :
    arrivalTimeMap c b x τ ∈ Set.Icc τ (obsHorizon Ω D T c) := by
  rw [arrivalTimeMap_apply, obsHorizon_apply]
  refine ⟨by linarith [div_nonneg (norm_nonneg (x - b τ)) hc.le], ?_⟩
  linarith [hτ.2, div_norm_sub_le_propagationThreshold hΩ_bdd hD_sub hc hx hbτ]

/-- Evaluating `retardedTime` at `arrivalTimeMap c b x τ` recovers `τ` for `τ ∈ [0, S]`. -/
theorem retardedTime_arrivalTimeMap_of_mem_Icc {τ : ℝ} (hS : 0 < S) (hc : 0 < c) (hc₀c : c₀ < c)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S))
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (hτ : τ ∈ Set.Icc 0 S) :
    retardedTime c (tangentExtendIcc 0 S b) x (arrivalTimeMap c b x τ) = τ := by
  have heq : arrivalTimeMap c b x τ = arrivalTimeMap c (tangentExtendIcc 0 S b) x τ := by
    rw [arrivalTimeMap_apply, arrivalTimeMap_apply, eqOn_tangentExtendIcc 0 S b hτ]
  rw [heq]
  exact retardedTime_arrivalTimeMap hc (lip_tangentExtend hS hb_c1 hderiv) hc₀c x τ

/-- Unique characterization of `arrivalTimeMap c b x τ` as the preimage of `τ ∈ [0, S]` under
`retardedTime c (tangentExtendIcc 0 S b) x`. -/
theorem eq_arrivalTimeMap_of_retardedTime_eq {t τ : ℝ} (hS : 0 < S) (hc : 0 < c) (hc₀c : c₀ < c)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S))
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (hτ : τ ∈ Set.Icc 0 S)
    (ht : retardedTime c (tangentExtendIcc 0 S b) x t = τ) :
    t = arrivalTimeMap c b x τ := by
  have h1 := arrivalTimeMap_retardedTime hc (lip_tangentExtend hS hb_c1 hderiv) hc₀c x t
  rw [ht, arrivalTimeMap_apply, eqOn_tangentExtendIcc 0 S b hτ] at h1
  rw [arrivalTimeMap_apply]
  exact h1.symm

/-- Step 4 (closed interval): for every `τ ∈ [0, S]`, there exists a unique
`t ∈ [‖x - b 0‖ / c, exitArrivalTime c b S x]` such that `r(x, t) = τ`, namely
`t = arrivalTimeMap c b x τ`. -/
theorem existsUnique_retardedTime_eq_of_mem_Icc {τ : ℝ} (hS : 0 < S) (hc : 0 < c) (hc₀c : c₀ < c)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S))
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (hτ : τ ∈ Set.Icc 0 S) :
    ∃! t : ℝ, t ∈ Set.Icc (‖x - b 0‖ / c) (exitArrivalTime c b S x) ∧
      retardedTime c (tangentExtendIcc 0 S b) x t = τ :=
  ⟨arrivalTimeMap c b x τ,
    ⟨arrivalTimeMap_mem_Icc_exitArrivalTime hS hc hc₀c hb_c1 hderiv hτ,
      retardedTime_arrivalTimeMap_of_mem_Icc hS hc hc₀c hb_c1 hderiv hτ⟩,
    fun _ ht ↦ eq_arrivalTimeMap_of_retardedTime_eq hS hc hc₀c hb_c1 hderiv hτ ht.2⟩

/-- Open-interval retarded-time inversion: for every `τ ∈ (0, S)`, there exists a unique
`t ∈ (‖x - b 0‖ / c, exitArrivalTime c b S x)` such that `r(x, t) = τ`. -/
theorem existsUnique_retardedTime_eq_of_mem_Ioo {τ : ℝ} (hS : 0 < S) (hc : 0 < c) (hc₀c : c₀ < c)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S))
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (hτ : τ ∈ Set.Ioo 0 S) :
    ∃! t : ℝ, t ∈ Set.Ioo (‖x - b 0‖ / c) (exitArrivalTime c b S x) ∧
      retardedTime c (tangentExtendIcc 0 S b) x t = τ :=
  ⟨arrivalTimeMap c b x τ,
    ⟨arrivalTimeMap_mem_Ioo_exitArrivalTime hS hc hc₀c hb_c1 hderiv hτ,
      retardedTime_arrivalTimeMap_of_mem_Icc hS hc hc₀c hb_c1 hderiv
        (Set.Ioo_subset_Icc_self hτ)⟩,
    fun _ ht ↦ eq_arrivalTimeMap_of_retardedTime_eq hS hc hc₀c hb_c1 hderiv
      (Set.Ioo_subset_Icc_self hτ) ht.2⟩

/-- Light-cone distance equation `‖x - b τ‖ = c * (t - τ)` whenever `r(x, t) = τ` for
`τ ∈ [0, S]`. -/
theorem norm_sub_eq_mul_sub_of_retardedTime_eq {t τ : ℝ} (hS : 0 < S) (hc : 0 < c) (hc₀c : c₀ < c)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S))
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (hτ : τ ∈ Set.Icc 0 S)
    (ht : retardedTime c (tangentExtendIcc 0 S b) x t = τ) :
    ‖x - b τ‖ = c * (t - τ) := by
  have heq := eq_arrivalTimeMap_of_retardedTime_eq hS hc hc₀c hb_c1 hderiv hτ ht
  rw [heq, arrivalTimeMap_apply, add_sub_cancel_left, mul_div_cancel₀ _ hc.ne']

/-- Algebraic recovery: if `obsMatrix x` is invertible and `t_tau : Fin 6 → ℝ` satisfies
`r(x m, t_tau m) = τ` for all `m : Fin 6`, then `b τ = reconstructPoint c x t_tau τ`. -/
theorem eq_reconstructPoint_of_retardedTime_eq {x : Fin 6 → E3} {t_tau : Fin 6 → ℝ} {τ : ℝ}
    (hS : 0 < S) (hc : 0 < c) (hc₀c : c₀ < c) (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S))
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (hτ : τ ∈ Set.Icc 0 S)
    (hX : IsUnit (obsMatrix x))
    (ht : ∀ m : Fin 6, retardedTime c (tangentExtendIcc 0 S b) (x m) (t_tau m) = τ) :
    b τ = reconstructPoint c x t_tau τ :=
  eq_reconstructPoint_of_norm_sub_eq hX fun m ↦
    norm_sub_eq_mul_sub_of_retardedTime_eq hS hc hc₀c hb_c1 hderiv hτ (ht m)

/-- Exact reconstruction identity using the forward arrival times
`m ↦ arrivalTimeMap c b (x m) τ` for all `τ ∈ [0, S]`. -/
theorem eq_reconstructPoint_arrivalTimeMap {x : Fin 6 → E3} {τ : ℝ} (hS : 0 < S) (hc : 0 < c)
    (hc₀c : c₀ < c) (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S))
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (hτ : τ ∈ Set.Icc 0 S)
    (hX : IsUnit (obsMatrix x)) :
    b τ = reconstructPoint c x (fun m ↦ arrivalTimeMap c b (x m) τ) τ :=
  eq_reconstructPoint_of_retardedTime_eq hS hc hc₀c hb_c1 hderiv hτ hX fun _ ↦
    retardedTime_arrivalTimeMap_of_mem_Icc hS hc hc₀c hb_c1 hderiv hτ

/-- Complete algorithmic reconstruction: given boundary observations `φ` matching
`movingSourceField c lam S b` at six points `x : Fin 6 → E3` with `IsUnit (obsMatrix x)`, any
six solutions `r_sol` of the retarded-time ODE on `[t_{x_m}, T_{x_m}]` and any arrival times
`t_tau m ∈ [t_{x_m}, T_{x_m}]` with `r_sol m (t_tau m) = τ` recover `b τ`. -/
theorem eq_reconstructPoint_of_isRetardedODESolOn {x : Fin 6 → E3} {φ : E3 → ℝ → ℝ}
    {r_sol : Fin 6 → ℝ → ℝ} {t_tau : Fin 6 → ℝ} {τ : ℝ} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hD_sub : closure D ⊆ Ω) (hS : 0 < S)
    (hT : propagationThreshold Ω D c < S) (hc : 0 < c) (hc₀c : c₀ < c) (hlam : 0 < lam)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S)) (hbD : Set.MapsTo b (Set.Icc 0 S) D)
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀)
    (hx : ∀ m : Fin 6, x m ∈ frontier Ω) (hX : IsUnit (obsMatrix x))
    (hφ : ∀ m : Fin 6, Set.EqOn (φ (x m)) (movingSourceField c lam S b (x m))
      (Set.Icc 0 (exitArrivalTime c b S (x m))))
    (hr : ∀ m : Fin 6, IsRetardedODESolOn c lam (φ (x m)) (wavefrontArrivalTime S φ (x m))
      (Set.Icc (wavefrontArrivalTime S φ (x m)) (exitArrivalTime c b S (x m))) (r_sol m))
    (hτ : τ ∈ Set.Icc 0 S)
    (ht_mem : ∀ m : Fin 6, t_tau m ∈
      Set.Icc (wavefrontArrivalTime S φ (x m)) (exitArrivalTime c b S (x m)))
    (ht_eq : ∀ m : Fin 6, r_sol m (t_tau m) = τ) :
    b τ = reconstructPoint c x t_tau τ := by
  refine eq_reconstructPoint_of_retardedTime_eq hS hc hc₀c hb_c1 hderiv hτ hX fun m ↦ ?_
  have htx_le : ‖x m - b 0‖ / c ≤ S :=
    (div_norm_sub_le_propagationThreshold hΩ_bdd hD_sub hc (hx m) (hbD ⟨le_rfl, hS.le⟩)).trans hT.le
  have hS_le : S ≤ exitArrivalTime c b S (x m) := by
    rw [exitArrivalTime_apply]; linarith [div_nonneg (norm_nonneg (x m - b S)) hc.le]
  have htx_congr : wavefrontArrivalTime S φ (x m) =
      wavefrontArrivalTime S (movingSourceField c lam S b) (x m) :=
    wavefrontArrivalTime_congr_Icc ((hφ m).mono (Set.Icc_subset_Icc_right hS_le))
  have htx_val : wavefrontArrivalTime S (movingSourceField c lam S b) (x m) = ‖x m - b 0‖ / c :=
    wavefrontArrivalTime_movingSourceField hΩ_open hD_sub hS hc hc₀c hlam hb_c1 hbD hderiv (hx m)
      htx_le
  have hJ_sub : Set.Icc (wavefrontArrivalTime S (movingSourceField c lam S b) (x m))
      (exitArrivalTime c b S (x m)) ⊆ Set.Icc 0 (exitArrivalTime c b S (x m)) :=
    Set.Icc_subset_Icc_left (htx_val ▸ div_nonneg (norm_nonneg _) hc.le)
  have hrm : IsRetardedODESolOn c lam (movingSourceField c lam S b (x m))
      (wavefrontArrivalTime S (movingSourceField c lam S b) (x m))
      (Set.Icc (wavefrontArrivalTime S (movingSourceField c lam S b) (x m))
        (exitArrivalTime c b S (x m))) (r_sol m) := by
    have hr' := hr m
    rw [htx_congr, isRetardedODESolOn_def] at hr'
    rw [isRetardedODESolOn_def]
    refine ⟨hr'.1, hr'.2.1, hr'.2.2.1, fun t ht ↦ ?_⟩
    have hEq := hr'.2.2.2 t ht
    rwa [hφ m (hJ_sub ht)] at hEq
  have hlt : ‖x m - b 0‖ / c < exitArrivalTime c b S (x m) := by
    have hsm := strictMono_arrivalTimeMap hc (lip_tangentExtend hS hb_c1 hderiv) hc₀c (x m) hS
    rw [arrivalTimeMap_zero, arrivalTimeMap_apply, eqOn_tangentExtendIcc 0 S b ⟨le_rfl, hS.le⟩,
      eqOn_tangentExtendIcc 0 S b ⟨hS.le, le_rfl⟩] at hsm
    rwa [exitArrivalTime_apply]
  have heqOn := eqOn_of_isRetardedODESolOn hΩ_open hD_sub hS hc hc₀c hlam hb_c1 hbD hderiv (hx m)
    htx_le ⟨hlt, le_rfl⟩ hrm
    (isRetardedODESolOn_retardedTime hΩ_open hD_sub hS hc hc₀c hlam hb_c1 hbD hderiv (hx m) htx_le)
  have hmem := ht_mem m
  rw [htx_congr] at hmem
  rw [← heqOn hmem, ht_eq m]

end StepFourAndFive

/-! ### Uniqueness of the moving point source trajectory from six boundary points -/

section Uniqueness

variable {Ω D : Set E3} {T c c₀ lam : ℝ} {b b₂ : ℝ → E3} {x : Fin 6 → E3}

/-- Horizon-agreement lemma: if `b` is $C^1$ subsonic into `D` on `[0, S₂]` with `S₁ ≤ S₂`,
then on `[0, exitArrivalTime c b S₁ p]` the horizon-`S₁` and horizon-`S₂` fields coincide. -/
theorem movingSourceField_eqOn_of_le_horizon {S₁ S₂ : ℝ} {p : E3} (hS₁ : 0 < S₁) (hS₁₂ : S₁ ≤ S₂)
    (hc : 0 < c) (hc₀c : c₀ < c) (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S₂))
    (hderiv : ∀ s ∈ Set.Icc 0 S₂, ‖derivWithin b (Set.Icc 0 S₂) s‖ ≤ c₀) (lam : ℝ) :
    Set.EqOn (movingSourceField c lam S₁ b p) (movingSourceField c lam S₂ b p)
      (Set.Icc 0 (exitArrivalTime c b S₁ p)) := by
  have hS₂ : 0 < S₂ := hS₁.trans_le hS₁₂
  have hb_c1₁ : ContDiffOn ℝ 1 b (Set.Icc 0 S₁) := hb_c1.mono (Set.Icc_subset_Icc_right hS₁₂)
  have hderiv₁ : ∀ s ∈ Set.Icc 0 S₁, ‖derivWithin b (Set.Icc 0 S₁) s‖ ≤ c₀ := fun s hs ↦ by
    have hd_eq : derivWithin b (Set.Icc 0 S₁) s = derivWithin b (Set.Icc 0 S₂) s := by
      have hda := (hb_c1.differentiableOn one_ne_zero s
        (Set.Icc_subset_Icc_right hS₁₂ hs)).hasDerivWithinAt
      exact (hda.mono (Set.Icc_subset_Icc_right hS₁₂)).derivWithin (uniqueDiffOn_Icc hS₁ s hs)
    rw [hd_eq]
    exact hderiv s (Set.Icc_subset_Icc_right hS₁₂ hs)
  intro t ht
  rcases lt_or_ge t (‖p - b 0‖ / c) with hlt | hge
  · rw [movingSourceField_eq_zero_of_lt hS₁ hc hc₀c hb_c1₁ hderiv₁ lam hlt,
      movingSourceField_eq_zero_of_lt hS₂ hc hc₀c hb_c1 hderiv lam hlt]
  · have hlip₁ := lip_tangentExtend hS₁ hb_c1₁ hderiv₁
    have hlip₂ := lip_tangentExtend hS₂ hb_c1 hderiv
    have hrt₁_mem : retardedTime c (tangentExtendIcc 0 S₁ b) p t ∈ Set.Icc 0 S₁ :=
      retardedTime_movingSource_mem_Icc hS₁ hc hc₀c hb_c1₁ hderiv₁ ⟨hge, ht.2⟩
    have hrt_eq : retardedTime c (tangentExtendIcc 0 S₁ b) p t =
        retardedTime c (tangentExtendIcc 0 S₂ b) p t := by
      rw [eq_retardedTime_iff hc hlip₂ hc₀c]
      rw [eqOn_tangentExtendIcc 0 S₂ b (Set.Icc_subset_Icc_right hS₁₂ hrt₁_mem),
        ← eqOn_tangentExtendIcc 0 S₁ b hrt₁_mem]
      exact retardedTime_eq_sub_norm_div hc hlip₁ hc₀c p t
    have hT₁_le : exitArrivalTime c b S₁ p ≤ exitArrivalTime c b S₂ p := by
      have hmono := (strictMono_arrivalTimeMap hc hlip₂ hc₀c p).monotone hS₁₂
      rw [arrivalTimeMap_apply, arrivalTimeMap_apply,
        eqOn_tangentExtendIcc 0 S₂ b ⟨hS₁.le, hS₁₂⟩,
        eqOn_tangentExtendIcc 0 S₂ b ⟨hS₂.le, le_rfl⟩] at hmono
      rwa [exitArrivalTime_apply, exitArrivalTime_apply]
    rw [movingSourceField_eq_of_mem_Icc hS₁ hc hc₀c hb_c1₁ hderiv₁ lam ⟨hge, ht.2⟩,
      movingSourceField_eq_of_mem_Icc hS₂ hc hc₀c hb_c1 hderiv lam ⟨hge, ht.2.trans hT₁_le⟩,
      ← hrt_eq]
    congr 2
    rw [dopplerFactorWithin_apply, dopplerFactorWithin_apply]
    have hd_eq : derivWithin b (Set.Icc 0 S₁) (retardedTime c (tangentExtendIcc 0 S₁ b) p t) =
        derivWithin b (Set.Icc 0 S₂) (retardedTime c (tangentExtendIcc 0 S₁ b) p t) := by
      have hda := (hb_c1.differentiableOn one_ne_zero _
        (Set.Icc_subset_Icc_right hS₁₂ hrt₁_mem)).hasDerivWithinAt
      exact (hda.mono (Set.Icc_subset_Icc_right hS₁₂)).derivWithin
        (uniqueDiffOn_Icc hS₁ _ hrt₁_mem)
    rw [hd_eq]

/-- Six-point uniqueness for horizon-$T$ trajectories: let `{x m}` (`m : Fin 6`)
be fixed points on `frontier Ω` with invertible `obsMatrix x`. If two subsonic $C^1$ trajectories
`b, b₂ : [0, T] → D` produce identical boundary fields `movingSourceField c lam T b (x m) t =
movingSourceField c lam T b₂ (x m) t` for all `m : Fin 6` and `t ∈ [0, T_obs]` (where
`T_obs = obsHorizon Ω D T c`), then `b` and `b₂` agree everywhere on `[0, T]`. -/
theorem trajectory_eqOn_of_movingSourceField_eqOn (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hD_sub : closure D ⊆ Ω) (hT_pos : 0 < T)
    (hT : propagationThreshold Ω D c < T) (hc : 0 < c) (hc₀c : c₀ < c) (hlam : 0 < lam)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 T)) (hbD : Set.MapsTo b (Set.Icc 0 T) D)
    (hderiv : ∀ s ∈ Set.Icc 0 T, ‖derivWithin b (Set.Icc 0 T) s‖ ≤ c₀)
    (hb₂_c1 : ContDiffOn ℝ 1 b₂ (Set.Icc 0 T)) (hb₂D : Set.MapsTo b₂ (Set.Icc 0 T) D)
    (hderiv₂ : ∀ s ∈ Set.Icc 0 T, ‖derivWithin b₂ (Set.Icc 0 T) s‖ ≤ c₀)
    (hx : ∀ m : Fin 6, x m ∈ frontier Ω) (hX : IsUnit (obsMatrix x))
    (hφ : ∀ m : Fin 6, Set.EqOn (movingSourceField c lam T b (x m))
      (movingSourceField c lam T b₂ (x m)) (Set.Icc 0 (obsHorizon Ω D T c))) :
    Set.EqOn b b₂ (Set.Icc 0 T) := by
  have hT_le_obs : T ≤ obsHorizon Ω D T c := by
    rw [obsHorizon_apply]
    linarith [propagationThreshold_pos hΩ_open hΩ_bdd hD_sub ⟨b 0, hbD ⟨le_rfl, hT_pos.le⟩⟩ hc]
  have hret_eq : ∀ m : Fin 6, Set.EqOn
      (retardedTime c (tangentExtendIcc 0 T b) (x m))
      (retardedTime c (tangentExtendIcc 0 T b₂) (x m))
      (Set.Icc (‖x m - b 0‖ / c) (exitArrivalTime c b T (x m))) := by
    intro m
    have htx_le : ‖x m - b 0‖ / c ≤ T :=
      (div_norm_sub_le_propagationThreshold hΩ_bdd hD_sub hc (hx m)
        (hbD ⟨le_rfl, hT_pos.le⟩)).trans hT.le
    have ht₂x_le : ‖x m - b₂ 0‖ / c ≤ T :=
      (div_norm_sub_le_propagationThreshold hΩ_bdd hD_sub hc (hx m)
        (hb₂D ⟨le_rfl, hT_pos.le⟩)).trans hT.le
    have htx_eq : ‖x m - b 0‖ / c = ‖x m - b₂ 0‖ / c := by
      rw [← wavefrontArrivalTime_movingSourceField hΩ_open hD_sub hT_pos hc hc₀c hlam hb_c1 hbD
        hderiv (hx m) htx_le,
        ← wavefrontArrivalTime_movingSourceField hΩ_open hD_sub hT_pos hc hc₀c hlam hb₂_c1 hb₂D
        hderiv₂ (hx m) ht₂x_le]
      exact wavefrontArrivalTime_congr_Icc ((hφ m).mono (Set.Icc_subset_Icc_right hT_le_obs))
    set M := min (exitArrivalTime c b T (x m)) (exitArrivalTime c b₂ T (x m))
    have hlt_b : ‖x m - b 0‖ / c < exitArrivalTime c b T (x m) := by
      have hsm := strictMono_arrivalTimeMap hc (lip_tangentExtend hT_pos hb_c1 hderiv) hc₀c
        (x m) hT_pos
      rw [arrivalTimeMap_zero, arrivalTimeMap_apply,
        eqOn_tangentExtendIcc 0 T b ⟨le_rfl, hT_pos.le⟩,
        eqOn_tangentExtendIcc 0 T b ⟨hT_pos.le, le_rfl⟩] at hsm
      rwa [exitArrivalTime_apply]
    have hlt_b₂ : ‖x m - b₂ 0‖ / c < exitArrivalTime c b₂ T (x m) := by
      have hsm := strictMono_arrivalTimeMap hc (lip_tangentExtend hT_pos hb₂_c1 hderiv₂) hc₀c
        (x m) hT_pos
      rw [arrivalTimeMap_zero, arrivalTimeMap_apply,
        eqOn_tangentExtendIcc 0 T b₂ ⟨le_rfl, hT_pos.le⟩,
        eqOn_tangentExtendIcc 0 T b₂ ⟨hT_pos.le, le_rfl⟩] at hsm
      rwa [exitArrivalTime_apply]
    have hlt_M : ‖x m - b 0‖ / c < M := lt_min hlt_b (htx_eq ▸ hlt_b₂)
    have hM_le_obs : M ≤ obsHorizon Ω D T c :=
      (min_le_left _ _).trans (exitArrivalTime_le_obsHorizon hΩ_bdd hD_sub hc (hx m)
        (hbD ⟨hT_pos.le, le_rfl⟩))
    have hode_b := isRetardedODESolOn_retardedTime_of_mem_Ioc hΩ_open hD_sub hT_pos hc hc₀c hlam
      hb_c1 hbD hderiv (hx m) htx_le ⟨hlt_M, min_le_left _ _⟩
    have hode_b₂_raw := isRetardedODESolOn_retardedTime_of_mem_Ioc hΩ_open hD_sub hT_pos hc hc₀c
      hlam hb₂_c1 hb₂D hderiv₂ (hx m) ht₂x_le ⟨htx_eq ▸ hlt_M, min_le_right _ _⟩
    have hwf_b := wavefrontArrivalTime_movingSourceField hΩ_open hD_sub hT_pos hc hc₀c hlam hb_c1
      hbD hderiv (hx m) htx_le
    have hwf_b₂ := wavefrontArrivalTime_movingSourceField hΩ_open hD_sub hT_pos hc hc₀c hlam hb₂_c1
      hb₂D hderiv₂ (hx m) ht₂x_le
    have hode_b₂ : IsRetardedODESolOn c lam (movingSourceField c lam T b (x m))
        (wavefrontArrivalTime T (movingSourceField c lam T b) (x m))
        (Set.Icc (wavefrontArrivalTime T (movingSourceField c lam T b) (x m)) M)
        (retardedTime c (tangentExtendIcc 0 T b₂) (x m)) := by
      rw [hwf_b, isRetardedODESolOn_def]
      rw [hwf_b₂, ← htx_eq, isRetardedODESolOn_def] at hode_b₂_raw
      refine ⟨hode_b₂_raw.1, hode_b₂_raw.2.1, hode_b₂_raw.2.2.1, fun t ht ↦ ?_⟩
      have hEq := hode_b₂_raw.2.2.2 t ht
      have ht_obs : t ∈ Set.Icc 0 (obsHorizon Ω D T c) :=
        ⟨(div_nonneg (norm_nonneg _) hc.le).trans ht.1, ht.2.trans hM_le_obs⟩
      rwa [← hφ m ht_obs] at hEq
    have hEqM := eqOn_of_isRetardedODESolOn hΩ_open hD_sub hT_pos hc hc₀c hlam hb_c1 hbD hderiv
      (hx m) htx_le ⟨hlt_M, min_le_left _ _⟩ hode_b hode_b₂
    rw [hwf_b] at hEqM
    have hExit_eq : exitArrivalTime c b T (x m) = exitArrivalTime c b₂ T (x m) := by
      rcases le_total (exitArrivalTime c b T (x m)) (exitArrivalTime c b₂ T (x m)) with hle | hge
      · have hM_eq : M = exitArrivalTime c b T (x m) := min_eq_left hle
        have hr_at := hEqM ⟨hlt_M.le, le_rfl⟩
        rw [hM_eq, exitArrivalTime_eq_arrivalTimeMap,
          retardedTime_arrivalTimeMap_of_mem_Icc hT_pos hc hc₀c hb_c1 hderiv
            ⟨hT_pos.le, le_rfl⟩] at hr_at
        have hT_eq := eq_arrivalTimeMap_of_retardedTime_eq hT_pos hc hc₀c hb₂_c1 hderiv₂
          ⟨hT_pos.le, le_rfl⟩ hr_at.symm
        rwa [← exitArrivalTime_eq_arrivalTimeMap, ← exitArrivalTime_eq_arrivalTimeMap] at hT_eq
      · have hM_eq : M = exitArrivalTime c b₂ T (x m) := min_eq_right hge
        have hr_at := hEqM ⟨hlt_M.le, le_rfl⟩
        rw [hM_eq, exitArrivalTime_eq_arrivalTimeMap,
          retardedTime_arrivalTimeMap_of_mem_Icc hT_pos hc hc₀c hb₂_c1 hderiv₂
            ⟨hT_pos.le, le_rfl⟩] at hr_at
        have hT_eq := eq_arrivalTimeMap_of_retardedTime_eq hT_pos hc hc₀c hb_c1 hderiv
          ⟨hT_pos.le, le_rfl⟩ hr_at
        rw [← exitArrivalTime_eq_arrivalTimeMap, ← exitArrivalTime_eq_arrivalTimeMap] at hT_eq
        exact hT_eq.symm
    have hM_eq : M = exitArrivalTime c b T (x m) := min_eq_left hExit_eq.le
    rwa [hM_eq] at hEqM
  intro τ hτ
  let t_tau : Fin 6 → ℝ := fun m ↦ arrivalTimeMap c b (x m) τ
  have hb_rec : b τ = reconstructPoint c x t_tau τ :=
    eq_reconstructPoint_arrivalTimeMap hT_pos hc hc₀c hb_c1 hderiv hτ hX
  have hb₂_rec : b₂ τ = reconstructPoint c x t_tau τ := by
    refine eq_reconstructPoint_of_retardedTime_eq hT_pos hc hc₀c hb₂_c1 hderiv₂ hτ hX fun m ↦ ?_
    have ht_mem := arrivalTimeMap_mem_Icc_exitArrivalTime (x := x m) hT_pos hc hc₀c hb_c1 hderiv hτ
    rw [← hret_eq m ht_mem]
    exact retardedTime_arrivalTimeMap_of_mem_Icc hT_pos hc hc₀c hb_c1 hderiv hτ
  rw [hb_rec, hb₂_rec]

/-- Nonnegativity `0 ≤ propagationThreshold Ω D c` holds unconditionally for bounded `Ω` with
`closure D ⊆ Ω` and `0 < c`. -/
theorem propagationThreshold_nonneg {Ω D : Set E3} {c : ℝ} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hD_sub : closure D ⊆ Ω) (hc : 0 < c) :
    0 ≤ propagationThreshold Ω D c := by
  rcases D.eq_empty_or_nonempty with rfl | hD_ne
  · rw [propagationThreshold_def]
    have hempty : {s : ℝ | ∃ x ∈ frontier Ω, ∃ y ∈ (∅ : Set E3), s = ‖x - y‖ / c} = ∅ := by
      ext s; simp
    rw [hempty, Real.sSup_empty]
  · exact (propagationThreshold_pos hΩ_open hΩ_bdd hD_sub hD_ne hc).le

/-- Six-point uniqueness for horizon-$T_{\mathrm{obs}}$ trajectories: if two subsonic $C^1$
trajectories `b, b₂ : [0, T_obs] → D` (where `T_obs = obsHorizon Ω D T c`) produce identical
boundary observations `movingSourceField c lam T_obs b (x m) t =
movingSourceField c lam T_obs b₂ (x m) t` for `m : Fin 6` and `t ∈ [0, T_obs]`, then `b` and `b₂`
agree everywhere on `[0, T]`. -/
theorem trajectory_eqOn_of_movingSourceField_obsHorizon_eqOn (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hD_sub : closure D ⊆ Ω) (hT_pos : 0 < T)
    (hT : propagationThreshold Ω D c < T) (hc : 0 < c) (hc₀c : c₀ < c) (hlam : 0 < lam)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 (obsHorizon Ω D T c)))
    (hbD : Set.MapsTo b (Set.Icc 0 (obsHorizon Ω D T c)) D)
    (hderiv : ∀ s ∈ Set.Icc 0 (obsHorizon Ω D T c),
      ‖derivWithin b (Set.Icc 0 (obsHorizon Ω D T c)) s‖ ≤ c₀)
    (hb₂_c1 : ContDiffOn ℝ 1 b₂ (Set.Icc 0 (obsHorizon Ω D T c)))
    (hb₂D : Set.MapsTo b₂ (Set.Icc 0 (obsHorizon Ω D T c)) D)
    (hderiv₂ : ∀ s ∈ Set.Icc 0 (obsHorizon Ω D T c),
      ‖derivWithin b₂ (Set.Icc 0 (obsHorizon Ω D T c)) s‖ ≤ c₀)
    (hx : ∀ m : Fin 6, x m ∈ frontier Ω) (hX : IsUnit (obsMatrix x))
    (hφ : ∀ m : Fin 6, Set.EqOn (movingSourceField c lam (obsHorizon Ω D T c) b (x m))
      (movingSourceField c lam (obsHorizon Ω D T c) b₂ (x m))
      (Set.Icc 0 (obsHorizon Ω D T c))) :
    Set.EqOn b b₂ (Set.Icc 0 T) := by
  set T_obs := obsHorizon Ω D T c
  have hT_le : T ≤ T_obs := by
    rw [show T_obs = T + propagationThreshold Ω D c from obsHorizon_apply Ω D T c]
    linarith [propagationThreshold_nonneg hΩ_open hΩ_bdd hD_sub hc]
  have hT_obs_pos : 0 < T_obs := hT_pos.trans_le hT_le
  have hret_eq : ∀ m : Fin 6, Set.EqOn
      (retardedTime c (tangentExtendIcc 0 T_obs b) (x m))
      (retardedTime c (tangentExtendIcc 0 T_obs b₂) (x m))
      (Set.Icc (‖x m - b 0‖ / c) T_obs) := by
    intro m
    have htx_lt : ‖x m - b 0‖ / c < T_obs :=
      ((div_norm_sub_le_propagationThreshold hΩ_bdd hD_sub hc (hx m)
        (hbD ⟨le_rfl, hT_obs_pos.le⟩)).trans_lt hT).trans_le hT_le
    have ht₂x_lt : ‖x m - b₂ 0‖ / c < T_obs :=
      ((div_norm_sub_le_propagationThreshold hΩ_bdd hD_sub hc (hx m)
        (hb₂D ⟨le_rfl, hT_obs_pos.le⟩)).trans_lt hT).trans_le hT_le
    have hwf_b := wavefrontArrivalTime_movingSourceField hΩ_open hD_sub hT_obs_pos hc hc₀c hlam
      hb_c1 hbD hderiv (hx m) htx_lt.le
    have hwf_b₂ := wavefrontArrivalTime_movingSourceField hΩ_open hD_sub hT_obs_pos hc hc₀c hlam
      hb₂_c1 hb₂D hderiv₂ (hx m) ht₂x_lt.le
    have htx_eq : ‖x m - b 0‖ / c = ‖x m - b₂ 0‖ / c := by
      rw [← hwf_b, ← hwf_b₂]
      exact wavefrontArrivalTime_congr_Icc (hφ m)
    have hode_b := isRetardedODESolOn_retardedTime_Icc hΩ_open hD_sub hT_obs_pos hc hc₀c hlam
      hb_c1 hbD hderiv (hx m) htx_lt
    have hode_b₂_raw := isRetardedODESolOn_retardedTime_Icc hΩ_open hD_sub hT_obs_pos hc hc₀c hlam
      hb₂_c1 hb₂D hderiv₂ (hx m) ht₂x_lt
    have hode_b₂ : IsRetardedODESolOn c lam (movingSourceField c lam T_obs b (x m))
        (wavefrontArrivalTime T_obs (movingSourceField c lam T_obs b) (x m))
        (Set.Icc (wavefrontArrivalTime T_obs (movingSourceField c lam T_obs b) (x m)) T_obs)
        (retardedTime c (tangentExtendIcc 0 T_obs b₂) (x m)) := by
      rw [hwf_b, isRetardedODESolOn_def]
      rw [hwf_b₂, ← htx_eq, isRetardedODESolOn_def] at hode_b₂_raw
      refine ⟨hode_b₂_raw.1, hode_b₂_raw.2.1, hode_b₂_raw.2.2.1, fun t ht ↦ ?_⟩
      have hEq := hode_b₂_raw.2.2.2 t ht
      have ht_obs : t ∈ Set.Icc 0 T_obs :=
        ⟨(div_nonneg (norm_nonneg _) hc.le).trans ht.1, ht.2⟩
      rwa [← hφ m ht_obs] at hEq
    have hT_obs_le_exit : T_obs ≤ exitArrivalTime c b T_obs (x m) := by
      rw [exitArrivalTime_apply]; linarith [div_nonneg (norm_nonneg (x m - b T_obs)) hc.le]
    have hEq := eqOn_of_isRetardedODESolOn hΩ_open hD_sub hT_obs_pos hc hc₀c hlam hb_c1 hbD hderiv
      (hx m) htx_lt.le ⟨htx_lt, hT_obs_le_exit⟩ hode_b hode_b₂
    rwa [hwf_b] at hEq
  intro τ hτ
  have hτ_obs : τ ∈ Set.Icc 0 T_obs := Set.Icc_subset_Icc_right hT_le hτ
  let t_tau : Fin 6 → ℝ := fun m ↦ arrivalTimeMap c b (x m) τ
  have hb_rec : b τ = reconstructPoint c x t_tau τ :=
    eq_reconstructPoint_arrivalTimeMap hT_obs_pos hc hc₀c hb_c1 hderiv hτ_obs hX
  have hb₂_rec : b₂ τ = reconstructPoint c x t_tau τ := by
    refine eq_reconstructPoint_of_retardedTime_eq hT_obs_pos hc hc₀c hb₂_c1 hderiv₂ hτ_obs hX
      fun m ↦ ?_
    have ht_lo := (arrivalTimeMap_mem_Icc_exitArrivalTime (x := x m) hT_obs_pos hc hc₀c hb_c1
      hderiv hτ_obs).1
    have ht_hi := (arrivalTimeMap_mem_Icc_obsHorizon hΩ_bdd hD_sub hc (hx m) hτ (hbD hτ_obs)).2
    rw [← hret_eq m ⟨ht_lo, ht_hi⟩]
    exact retardedTime_arrivalTimeMap_of_mem_Icc hT_obs_pos hc hc₀c hb_c1 hderiv hτ_obs
  rw [hb_rec, hb₂_rec]

/-- Distributional wave-equation bridge to six-point uniqueness: any causal distributional
solutions `U, U₂` of the moving point source wave equation on `{z : Spacetime3 | z.snd < T_obs}`
for subsonic $C^1$ trajectories `b, b₂ : [0, T_obs] → D` agree on
`{z : Spacetime3 | z.snd < T_obs}` with `movingSourceDist`, and equality of their induced boundary
fields at six points `x : Fin 6 → E3` with invertible `obsMatrix x` over `[0, T_obs]` uniquely
determines `b` on `[0, T]`. -/
theorem trajectory_eqOn_of_waveOpDist_eq {U U₂ : 𝓓'((⊤ : Opens Spacetime3), ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hD_sub : closure D ⊆ Ω) (hT_pos : 0 < T)
    (hT : propagationThreshold Ω D c < T) (hc : 0 < c) (hc₀c : c₀ < c) (hlam : 0 < lam)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 (obsHorizon Ω D T c)))
    (hbD : Set.MapsTo b (Set.Icc 0 (obsHorizon Ω D T c)) D)
    (hderiv : ∀ s ∈ Set.Icc 0 (obsHorizon Ω D T c),
      ‖derivWithin b (Set.Icc 0 (obsHorizon Ω D T c)) s‖ ≤ c₀)
    (hb₂_c1 : ContDiffOn ℝ 1 b₂ (Set.Icc 0 (obsHorizon Ω D T c)))
    (hb₂D : Set.MapsTo b₂ (Set.Icc 0 (obsHorizon Ω D T c)) D)
    (hderiv₂ : ∀ s ∈ Set.Icc 0 (obsHorizon Ω D T c),
      ‖derivWithin b₂ (Set.Icc 0 (obsHorizon Ω D T c)) s‖ ≤ c₀)
    (hU_past : IsVanishingOn U {z : Spacetime3 | z.snd < 0})
    (hU_wave : IsVanishingOn (waveOpDist c U -
        movingPointSourceImpulse lam (tangentExtendIcc 0 (obsHorizon Ω D T c) b))
      {z : Spacetime3 | z.snd < obsHorizon Ω D T c})
    (hU₂_past : IsVanishingOn U₂ {z : Spacetime3 | z.snd < 0})
    (hU₂_wave : IsVanishingOn (waveOpDist c U₂ -
        movingPointSourceImpulse lam (tangentExtendIcc 0 (obsHorizon Ω D T c) b₂))
      {z : Spacetime3 | z.snd < obsHorizon Ω D T c})
    (hx : ∀ m : Fin 6, x m ∈ frontier Ω) (hX : IsUnit (obsMatrix x))
    (hφ : ∀ m : Fin 6, Set.EqOn (movingSourceField c lam (obsHorizon Ω D T c) b (x m))
      (movingSourceField c lam (obsHorizon Ω D T c) b₂ (x m))
      (Set.Icc 0 (obsHorizon Ω D T c))) :
    IsVanishingOn (U - movingSourceDist c lam (obsHorizon Ω D T c) b)
        {z : Spacetime3 | z.snd < obsHorizon Ω D T c} ∧
      IsVanishingOn (U₂ - movingSourceDist c lam (obsHorizon Ω D T c) b₂)
        {z : Spacetime3 | z.snd < obsHorizon Ω D T c} ∧
      Set.EqOn b b₂ (Set.Icc 0 T) := by
  have hT_obs_pos : 0 < obsHorizon Ω D T c := by
    rw [obsHorizon_apply]; linarith [propagationThreshold_nonneg hΩ_open hΩ_bdd hD_sub hc]
  exact ⟨isVanishingOn_sub_movingSourceDist_of_waveOpDist hT_obs_pos hc hc₀c hb_c1 hderiv lam
      hU_past hU_wave,
    isVanishingOn_sub_movingSourceDist_of_waveOpDist hT_obs_pos hc hc₀c hb₂_c1 hderiv₂ lam
      hU₂_past hU₂_wave,
    trajectory_eqOn_of_movingSourceField_obsHorizon_eqOn hΩ_open hΩ_bdd hD_sub hT_pos hT hc hc₀c
      hlam hb_c1 hbD hderiv hb₂_c1 hb₂D hderiv₂ hx hX hφ⟩

end Uniqueness

end Papers.arxiv_2203_07164
