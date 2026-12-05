module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cenk Demir, Shumon Koga, Miroslav Krstic,
   "Neuron Growth Output-Feedback Control by PDE Backstepping", arXiv:2203.16733,
   https://arxiv.org/abs/2203.16733. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16733.ObserverStability

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import PaperLib.MeasureTheory.Integral.MovingBoundaryWedge

/-!
# Observer Lyapunov Decay and Exponential Stability (Lemma 1 & Theorem 1)

This module formalizes the observer Lyapunov functional `\tilde{V}` (`\eqref{tilde-V-total}`–
`\eqref{eqn:Vtil2}`), moving-domain energy differentiation and quadratic-form derivative helpers,
Lemma 1 (, `\dot{\tilde{V}} ≤ -α₁ \tilde{V}`), Theorem 1
(, global exponential stability of the observer estimation error in the
spatial `H¹` norm), and a joint non-vacuity witness on `biologicalParams` for `arXiv:2203.16733`
("Neuron Growth Output-Feedback Control by PDE Backstepping" by Cenk Demir, Shumon Koga, and
Miroslav Krstic).

All results are proved under standard Lean axioms.

## Main declarations

* `observerLyapunov`, `observerLyapunov_def`, `observerLyapunov_nonneg`: observer target-system
  Lyapunov functional `\tilde{V}(t)` (`\eqref{tilde-V-total}`–`\eqref{eqn:Vtil2}`).
* `hasDerivWithinAt_half_integral_sq_of_reg`,
  `hasDerivWithinAt_half_integral_spaceDeriv_sq_of_reg`, `hasDerivWithinAt_quadForm_finTwo`:
  moving-domain `L²` and `H¹` seminorm time-derivative identities and `2 × 2` symmetric quadratic
  form differentiation.
* `observer_lyapunov_decay_with_h2_guarded`, `observer_lyapunov_decay_with_h2`,
  `observer_lyapunov_decay`: Lemma 1, establishing
  `\dot{\tilde{V}} ≤ -α₁ \tilde{V}` for sufficiently large weights `d₁, d₂ > 0`.
* `observerLyapunov_sandwich_at`, `observerErrorMeasure`, `observer_exponential_stability`:
  pointwise Lyapunov/norm equivalence, spatial `H¹` plus Euclidean observer estimation error
  measure `\tilde{\Phi}(t)`, and Theorem 1 (,
  `\tilde{\Phi}(t) ≤ M \tilde{\Phi}(0) e^{-κ t}`).
* `exists_observer_stability_witness`: joint non-vacuity check on `biologicalParams` with
  admissible gains `l₁ = 1, l₂ = 0.1, lam = 0.05, gamma₁ = D / a`.

## Source correspondence

* `BIB_CDC21.tex` (Section 3, Subsection 3.4):
  , –, .
-/

public section

namespace Papers.arxiv_2203_16733

open Filter MeasureTheory Set
open scoped ContDiff Interval Matrix Topology

/-! ### 1. Moving-Domain Energy Differentiation and Quadratic-Form Helpers -/

section EnergyAndQuadraticHelpers

private lemma contDiffOn_one_of_hasDerivWithinAt_Ici' {l l' : ℝ → ℝ}
    (hl_deriv : ∀ t ≥ 0, HasDerivWithinAt l (l' t) (Set.Ici 0) t)
    (hl'_cont : ContinuousOn l' (Set.Ici 0)) :
    ContDiffOn ℝ 1 l (Set.Ici 0) := by
  have huniq : UniqueDiffOn ℝ (Set.Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  have hdiff : DifferentiableOn ℝ l (Set.Ici 0) :=
    fun t ht ↦ (hl_deriv t ht).differentiableWithinAt
  have hcont_fd : ContinuousOn (fderivWithin ℝ l (Set.Ici 0)) (Set.Ici 0) := by
    have hmap : ContinuousOn (fun t : ℝ ↦ l' t • ContinuousLinearMap.id ℝ ℝ) (Set.Ici 0) :=
      hl'_cont.smul continuousOn_const
    refine hmap.congr fun t ht ↦ ?_
    ext
    have hd := (hl_deriv t ht).hasFDerivWithinAt
    rw [hd.fderivWithin (huniq t ht)]
    simp [smul_eq_mul, mul_comm]
  exact contDiffOn_succ_of_fderivWithin hdiff (fun h ↦ by simp at h)
    (contDiffOn_zero.mpr hcont_fd)

/-- Moving-domain `L²`-energy time derivative along a regular solution `w`. -/
theorem hasDerivWithinAt_half_integral_sq_of_reg {w : ℝ → ℝ → ℝ} {l l' : ℝ → ℝ}
    (hw : IsMovingDomainReg w l)
    (hl_deriv : ∀ t ≥ 0, HasDerivWithinAt l (l' t) (Set.Ici 0) t)
    (hl'_cont : ContinuousOn l' (Set.Ici 0))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hl0 : 0 ≤ l t₀) :
    HasDerivWithinAt (fun t ↦ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..(l t), w x t ^ 2)
      ((1 / 2 : ℝ) * w (l t₀) t₀ ^ 2 * l' t₀ + ∫ x in (0 : ℝ)..(l t₀), w x t₀ * timeDeriv w x t₀)
      (Set.Ici 0) t₀ := by
  rcases hw with ⟨U, hU, hlU, hu1, _⟩
  have hl_cd := contDiffOn_one_of_hasDerivWithinAt_Ici' hl_deriv hl'_cont
  obtain ⟨A, B, t₁, t₂, hA, hB, _, ht₀_mem, ht_sub, ht_nhd, hrect, hl_maps⟩ :=
    exists_moving_rect_Ici hU hlU hl_cd.continuousOn ht₀ hl0
  have hd_icc := intervalIntegral.hasDerivWithinAt_half_integral_sq
    (hu1.continuousOn.mono hrect)
    ((continuousOn_timeDeriv hU hu1).mono hrect)
    (fun x hx t ht ↦ (hasDerivWithinAt_timeDeriv hU hu1 (hrect ⟨hx, ht⟩)).mono ht_sub)
    ⟨hA.le, hl0.trans hB.le⟩ ht₀_mem
    (eventually_mem_nhdsWithin.mono fun _ ht ↦ hl_maps ht)
    ((hl_deriv t₀ ht₀).mono ht_sub)
  exact hd_icc.mono_of_mem_nhdsWithin ht_nhd

/-- Moving-domain `H¹`-seminorm time derivative with spatial integration by parts along a regular
solution `w` on `[0, l(t₀)]`. -/
theorem hasDerivWithinAt_half_integral_spaceDeriv_sq_of_reg {w : ℝ → ℝ → ℝ} {l l' : ℝ → ℝ}
    (hw : IsMovingDomainReg w l)
    (hl_deriv : ∀ t ≥ 0, HasDerivWithinAt l (l' t) (Set.Ici 0) t)
    (hl'_cont : ContinuousOn l' (Set.Ici 0))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hl0 : 0 ≤ l t₀) :
    HasDerivWithinAt (fun t ↦ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..(l t), spaceDeriv w x t ^ 2)
      ((1 / 2 : ℝ) * spaceDeriv w (l t₀) t₀ ^ 2 * l' t₀ +
        spaceDeriv w (l t₀) t₀ * timeDeriv w (l t₀) t₀ -
        spaceDeriv w 0 t₀ * timeDeriv w 0 t₀ -
        ∫ x in (0 : ℝ)..(l t₀), spaceDeriv2 w x t₀ * timeDeriv w x t₀)
      (Set.Ici 0) t₀ := by
  rcases hw with ⟨U, hU, hlU, hu1, hux1⟩
  have hl_cd := contDiffOn_one_of_hasDerivWithinAt_Ici' hl_deriv hl'_cont
  obtain ⟨A, B, t₁, t₂, hA, hB, _, ht₀_mem, ht_sub, ht_nhd, hrect, hl_maps⟩ :=
    exists_moving_rect_Ici hU hlU hl_cd.continuousOn ht₀ hl0
  have hd_icc := intervalIntegral.hasDerivWithinAt_half_integral_sq
    (w := spaceDeriv w) (wt := timeDeriv (spaceDeriv w))
    ((continuousOn_spaceDeriv hU hu1).mono hrect)
    ((continuousOn_timeDeriv_spaceDeriv hU hux1).mono hrect)
    (fun x hx t ht ↦
      (hasDerivWithinAt_timeDeriv_spaceDeriv hU hux1 (hrect ⟨hx, ht⟩)).mono ht_sub)
    ⟨hA.le, hl0.trans hB.le⟩ ht₀_mem
    (eventually_mem_nhdsWithin.mono fun _ ht ↦ hl_maps ht)
    ((hl_deriv t₀ ht₀).mono ht_sub)
  have hd := hd_icc.mono_of_mem_nhdsWithin ht_nhd
  have hsub_icc : Icc (0 : ℝ) (l t₀) ⊆ Icc A B := Icc_subset_Icc hA.le hB.le
  have hibp := intervalIntegral.integral_deriv_mul_deriv_time_eq_of_nonneg hl0
    (((continuousOn_spaceDeriv hU hu1).mono hrect).comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ ⟨hsub_icc hx, ht₀_mem⟩)
    (((continuousOn_timeDeriv hU hu1).mono hrect).comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ ⟨hsub_icc hx, ht₀_mem⟩)
    (fun x hx ↦ hasDerivAt_spaceDeriv2 hU hux1 (hrect ⟨hsub_icc (Ioo_subset_Icc_self hx), ht₀_mem⟩))
    (fun x hx ↦ hasDerivAt_timeDeriv_eq_timeDeriv_spaceDeriv hU hu1 hux1
      (hrect ⟨hsub_icc (Ioo_subset_Icc_self hx), ht₀_mem⟩))
    ((((continuousOn_spaceDeriv2 hU hux1).mono hrect).comp
      (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ ⟨hsub_icc hx, ht₀_mem⟩).intervalIntegrable_of_Icc hl0)
    ((((continuousOn_timeDeriv_spaceDeriv hU hux1).mono hrect).comp
      (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ ⟨hsub_icc hx, ht₀_mem⟩).intervalIntegrable_of_Icc hl0)
  dsimp only [Function.comp_apply, Function.uncurry_apply_pair, id_eq] at hibp
  refine hd.congr_deriv ?_
  linarith only [hibp]

/-- Time derivative of a `2 × 2` symmetric quadratic form `X(t)ᵀ P X(t)` along a trajectory
solving `X'(t) = M *ᵥ X(t)` where `Mᵀ P + P M = -Q`. -/
theorem hasDerivWithinAt_quadForm_finTwo {P Q M : Matrix (Fin 2) (Fin 2) ℝ}
    (hP_symm : P.IsSymm) (hlyap : Mᵀ * P + P * M = -Q)
    {X : ℝ → Fin 2 → ℝ} {t : ℝ}
    (hX : HasDerivWithinAt X (M *ᵥ X t) (Set.Ici 0) t) :
    HasDerivWithinAt (fun s ↦ dotProduct (X s) (P *ᵥ X s))
      (-dotProduct (X t) (Q *ᵥ X t)) (Set.Ici 0) t := by
  have hc : ∀ i : Fin 2, HasDerivWithinAt (fun s ↦ X s i) ((M *ᵥ X t) i) (Set.Ici 0) t := fun i ↦ by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
        i).hasFDerivAt.comp_hasDerivWithinAt t hX
  have hprod : ∀ i j : Fin 2, HasDerivWithinAt (fun s ↦ X s i * (P i j * X s j))
      ((M *ᵥ X t) i * (P i j * X t j) + X t i * (P i j * (M *ᵥ X t) j)) (Set.Ici 0) t :=
    fun i j ↦ (hc i).mul ((hc j).const_mul (P i j))
  have hsum : HasDerivWithinAt
      (fun s ↦ (X s 0 * (P 0 0 * X s 0) + X s 0 * (P 0 1 * X s 1)) +
        (X s 1 * (P 1 0 * X s 0) + X s 1 * (P 1 1 * X s 1)))
      (((M *ᵥ X t) 0 * (P 0 0 * X t 0) + X t 0 * (P 0 0 * (M *ᵥ X t) 0)) +
        ((M *ᵥ X t) 0 * (P 0 1 * X t 1) + X t 0 * (P 0 1 * (M *ᵥ X t) 1)) +
        (((M *ᵥ X t) 1 * (P 1 0 * X t 0) + X t 1 * (P 1 0 * (M *ᵥ X t) 0)) +
          ((M *ᵥ X t) 1 * (P 1 1 * X t 1) + X t 1 * (P 1 1 * (M *ᵥ X t) 1))))
      (Set.Ici 0) t :=
    ((hprod 0 0).add (hprod 0 1)).add ((hprod 1 0).add (hprod 1 1))
  have heq_fn : (fun s ↦ (X s 0 * (P 0 0 * X s 0) + X s 0 * (P 0 1 * X s 1)) +
      (X s 1 * (P 1 0 * X s 0) + X s 1 * (P 1 1 * X s 1))) =
      fun s ↦ dotProduct (X s) (P *ᵥ X s) := by
    ext s; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  rw [heq_fn] at hsum
  have hP01 : P 1 0 = P 0 1 := congrFun (congrFun hP_symm 0) 1
  have hQ00 := congrFun (congrFun hlyap 0) 0
  have hQ01 := congrFun (congrFun hlyap 0) 1
  have hQ10 := congrFun (congrFun hlyap 1) 0
  have hQ11 := congrFun (congrFun hlyap 1) 1
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply,
    Fin.sum_univ_two] at hQ00 hQ01 hQ10 hQ11
  refine hsum.congr_deriv ?_
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  simp only [hP01] at hQ00 hQ01 hQ10 hQ11 ⊢
  linear_combination (X t 0 ^ 2) * hQ00 + (X t 0 * X t 1) * hQ01 +
    (X t 1 * X t 0) * hQ10 + (X t 1 ^ 2) * hQ11

end EnergyAndQuadraticHelpers

/-! ### 2. Observer Lyapunov Functional and Lemma 1 -/

section ObserverLyapunovDecay

/-- Observer error target-system Lyapunov functional
`\tilde{V}(t) = \frac{1}{2} d_1 \|\tilde{w}\|^2 + \frac{1}{2} \|\tilde{w}_x\|^2 +`
`d_2 \tilde{X}^\top P \tilde{X} + \frac{\gamma_1}{2} \tilde{w}(0, t)^2`
(`\eqref{tilde-V-total}`–`\eqref{eqn:Vtil2}`). -/
noncomputable def observerLyapunov (P_obs : Matrix (Fin 2) (Fin 2) ℝ)
    (d₁ d₂ gamma₁ : ℝ) (l : ℝ → ℝ) (w_tilde : ℝ → ℝ → ℝ) (X_tilde : ℝ → Fin 2 → ℝ)
    (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * d₁ * (∫ x in (0 : ℝ)..(l t), w_tilde x t ^ 2) +
    (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..(l t), spaceDeriv w_tilde x t ^ 2) +
    d₂ * dotProduct (X_tilde t) (P_obs *ᵥ X_tilde t) +
    (gamma₁ / 2) * w_tilde 0 t ^ 2

theorem observerLyapunov_def (P_obs : Matrix (Fin 2) (Fin 2) ℝ)
    (d₁ d₂ gamma₁ : ℝ) (l : ℝ → ℝ) (w_tilde : ℝ → ℝ → ℝ) (X_tilde : ℝ → Fin 2 → ℝ)
    (t : ℝ) :
    observerLyapunov P_obs d₁ d₂ gamma₁ l w_tilde X_tilde t =
      (1 / 2 : ℝ) * d₁ * (∫ x in (0 : ℝ)..(l t), w_tilde x t ^ 2) +
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..(l t), spaceDeriv w_tilde x t ^ 2) +
        d₂ * dotProduct (X_tilde t) (P_obs *ᵥ X_tilde t) +
        (gamma₁ / 2) * w_tilde 0 t ^ 2 := by
  unfold observerLyapunov; rfl

/-- Nonnegativity of `observerLyapunov` for nonnegative weights `d₁, d₂, gamma₁`, positive-definite
`P_obs`, and `0 ≤ l t`. -/
theorem observerLyapunov_nonneg {P_obs : Matrix (Fin 2) (Fin 2) ℝ} (hP : P_obs.PosDef)
    {d₁ d₂ gamma₁ t : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hgamma₁ : 0 ≤ gamma₁)
    {l : ℝ → ℝ} (hl : 0 ≤ l t) (w_tilde : ℝ → ℝ → ℝ) (X_tilde : ℝ → Fin 2 → ℝ) :
    0 ≤ observerLyapunov P_obs d₁ d₂ gamma₁ l w_tilde X_tilde t := by
  rw [observerLyapunov_def]
  have h1 : 0 ≤ ∫ x in (0 : ℝ)..(l t), w_tilde x t ^ 2 :=
    intervalIntegral.integral_nonneg hl fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∫ x in (0 : ℝ)..(l t), spaceDeriv w_tilde x t ^ 2 :=
    intervalIntegral.integral_nonneg hl fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ dotProduct (X_tilde t) (P_obs *ᵥ X_tilde t) := by
    have hr := hP.isHermitian.minEigenvalue_mul_dotProduct_le (X_tilde t)
    have hdot_nn : 0 ≤ dotProduct (X_tilde t) (X_tilde t) := by
      simp only [dotProduct, Fin.sum_univ_two, ← sq]
      positivity
    exact (mul_nonneg hP.minEigenvalue_pos.le hdot_nn).trans hr
  have h4 : 0 ≤ w_tilde 0 t ^ 2 := sq_nonneg _
  positivity

private lemma dotProduct_finTwo_sq_le (u v : Fin 2 → ℝ) :
    dotProduct u v ^ 2 ≤ (∑ i : Fin 2, u i ^ 2) * (∑ i : Fin 2, v i ^ 2) := by
  simp only [dotProduct, Fin.sum_univ_two]
  nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0)]

/-- Pointwise guarded form of Lemma 1 retaining the `-\frac{7}{16} D \|\tilde{w}_{xx}\|^2`
dissipation term, with `d₁, d₂, α₁` independent of `(l, l', w_tilde, X_tilde)`. -/
theorem observer_lyapunov_decay_with_h2_guarded (p : AxonParams)
    {l_bar v_bar lam gamma₁ l₁ l₂ : ℝ} (hl_bar : 0 < l_bar) (hv_bar_nn : 0 ≤ v_bar)
    (hv_bar : v_bar ≤ min (p.D / (8 * l_bar)) ((p.g + lam) / (2 * gamma₁)))
    (hlam : 0 < lam) (hgamma₁ : p.a / p.D ≤ gamma₁)
    {P_obs Q_obs : Matrix (Fin 2) (Fin 2) ℝ}
    (hP_symm : P_obs.IsSymm) (hP_pos : P_obs.PosDef) (hQ_pos : Q_obs.PosDef)
    (hlyap : (observerErrorMat p l₁ l₂)ᵀ * P_obs + P_obs * observerErrorMat p l₁ l₂ = -Q_obs) :
    ∃ d₁ d₂ α₁ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧ 0 < α₁ ∧
      ∀ {l l' : ℝ → ℝ} {w_tilde : ℝ → ℝ → ℝ} {X_tilde : ℝ → Fin 2 → ℝ},
        (∀ s ≥ 0, HasDerivWithinAt l (l' s) (Set.Ici 0) s) →
        ContinuousOn l' (Set.Ici 0) →
        IsObserverTargetSolGuarded p w_tilde X_tilde l l'
          (fun x y ↦ observerKernelQ p lam gamma₁ (x, y)) l₁ l₂ lam gamma₁ →
        ∀ {t : ℝ}, 0 ≤ t → 0 < l t → l t ≤ l_bar → |l' t| ≤ v_bar →
          ∃ V_tilde_t : ℝ,
            HasDerivWithinAt (observerLyapunov P_obs d₁ d₂ gamma₁ l w_tilde X_tilde)
              V_tilde_t (Set.Ici 0) t ∧
            V_tilde_t ≤ -α₁ * observerLyapunov P_obs d₁ d₂ gamma₁ l w_tilde X_tilde t -
              (7 / 16 : ℝ) * p.D * (∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_tilde x t ^ 2) := by
  have hD : 0 < p.D := p.hD
  have ha : 0 < p.a := p.ha
  have hg : 0 < p.g := p.hg
  have hgamma₁_pos : 0 < gamma₁ := lt_of_lt_of_le (div_pos ha hD) hgamma₁
  have hDgamma₁ : p.a ≤ p.D * gamma₁ := ((div_le_iff₀ hD).mp hgamma₁).trans_eq (mul_comm _ _)
  have hv_bar1 : v_bar ≤ p.D / (8 * l_bar) := hv_bar.trans (min_le_left _ _)
  obtain ⟨M_ker, hM_ker_pos, hbox⟩ := observerKernel_box_bounds p lam gamma₁ l_bar
  let H_sq : ℝ := ∑ i : Fin 2, plantH p i ^ 2
  let HA_sq : ℝ := ∑ i : Fin 2, (Matrix.vecMul (plantH p) (observerErrorMat p l₁ l₂)) i ^ 2
  let C_G : ℝ := l_bar * (p.D * M_ker + (p.a + v_bar) * M_ker) ^ 2
  let d₁ : ℝ := max (((5 / 16 : ℝ) * (p.D * gamma₁ ^ 2 / l_bar) + 1) / (p.a / 2))
    (((2 * p.a ^ 2 / p.D) + 1 / 2) / p.D)
  have hd₁_pos : 0 < d₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hd₁_0 : ((5 / 16 : ℝ) * (p.D * gamma₁ ^ 2 / l_bar) + 1) / (p.a / 2) ≤ d₁ := le_max_left _ _
  have hd₁_x : ((2 * p.a ^ 2 / p.D) + 1 / 2) / p.D ≤ d₁ := le_max_right _ _
  let C_X : ℝ :=
    (8 * l_bar * d₁ ^ 2 * p.D + d₁ * (v_bar + p.a) / 2 +
      (d₁ / (2 * (p.g + lam)) + 2 / p.D) * C_G +
      8 * l_bar * (p.g + lam) ^ 2 / p.D) * H_sq +
      (8 * l_bar / p.D) * HA_sq
  have hC_X_nn : 0 ≤ C_X := by
    dsimp [C_X, H_sq, HA_sq, C_G]
    positivity
  let q_min : ℝ := hQ_pos.isHermitian.minEigenvalue
  let p_max : ℝ := hP_pos.isHermitian.maxEigenvalue
  have hq_min : 0 < q_min := hQ_pos.minEigenvalue_pos
  have hp_max : 0 < p_max :=
    hP_pos.minEigenvalue_pos.trans_le hP_pos.isHermitian.minEigenvalue_le_maxEigenvalue
  let d₂ : ℝ := (2 * C_X) / q_min + 1
  have hd₂_pos : 0 < d₂ := by dsimp [d₂]; positivity
  let α₁ : ℝ := min (p.g + lam) (min 1 (min (q_min / (2 * p_max)) (2 / gamma₁)))
  have hα₁_pos : 0 < α₁ := by
    dsimp [α₁]
    exact lt_min (by positivity) (lt_min zero_lt_one (lt_min (by positivity) (by positivity)))
  refine ⟨d₁, d₂, α₁, hd₁_pos, hd₂_pos, hα₁_pos, ?_⟩
  intro l l' w_tilde X_tilde hl_deriv hl'_cont hsol t ht hl_pos hl_le hv_abs
  rw [isObserverTargetSolGuarded_iff] at hsol
  rcases hsol with ⟨hw_reg, hpde, hbc0, hbcL, hode⟩
  let Q := observerKernelQ p lam gamma₁
  let G : ℝ → ℝ → ℝ := fun x t ↦
    p.D * partialSnd Q (x, l t) + (p.a - l' t) * Q (x, l t)
  let V₁₁' : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) * d₁ * w_tilde (l t) t ^ 2 * l' t +
      d₁ * ∫ x in (0 : ℝ)..(l t), w_tilde x t * timeDeriv w_tilde x t
  let V₁₂' : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) * spaceDeriv w_tilde (l t) t ^ 2 * l' t +
      spaceDeriv w_tilde (l t) t * timeDeriv w_tilde (l t) t -
      spaceDeriv w_tilde 0 t * timeDeriv w_tilde 0 t -
      ∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_tilde x t * timeDeriv w_tilde x t
  let V₂' : ℝ → ℝ := fun t ↦ -d₂ * dotProduct (X_tilde t) (Q_obs *ᵥ X_tilde t)
  let V₀' : ℝ → ℝ := fun t ↦ gamma₁ * w_tilde 0 t * timeDeriv w_tilde 0 t
  refine ⟨V₁₁' t + V₁₂' t + V₂' t + V₀' t, ?_⟩
  have hl_nn : 0 ≤ l t := hl_pos.le
  rcases hw_reg with ⟨U, hU, hlU, hu1, hux1⟩
  have hw_reg' : IsMovingDomainReg w_tilde l := ⟨U, hU, hlU, hu1, hux1⟩
  have hd₁₁ := (hasDerivWithinAt_half_integral_sq_of_reg hw_reg' hl_deriv hl'_cont ht
    hl_nn).const_mul d₁
  have hd₁₂ := hasDerivWithinAt_half_integral_spaceDeriv_sq_of_reg hw_reg' hl_deriv hl'_cont ht
    hl_nn
  have hd₂ := (hasDerivWithinAt_quadForm_finTwo hP_symm hlyap (hode t ht)).const_mul d₂
  have hd₀ : HasDerivWithinAt (fun s ↦ (gamma₁ / 2) * w_tilde 0 s ^ 2)
      (gamma₁ * w_tilde 0 t * timeDeriv w_tilde 0 t) (Set.Ici 0) t := by
    have h0 := hasDerivWithinAt_timeDeriv hU hu1 ⟨hlU ⟨ht, le_rfl, hl_nn⟩, trivial, ht⟩
    refine (((h0.mul h0).congr (fun s _ ↦ sq (w_tilde 0 s))
      (sq (w_tilde 0 t))).const_mul (gamma₁ / 2)).congr_deriv ?_
    ring
  have htot_deriv : HasDerivWithinAt (observerLyapunov P_obs d₁ d₂ gamma₁ l w_tilde X_tilde)
      (V₁₁' t + V₁₂' t + V₂' t + V₀' t) (Set.Ici 0) t := by
    have hsum := ((hd₁₁.add hd₁₂).add hd₂).add hd₀
    have heq_V :
        ((((fun y ↦ d₁ * ((1 / 2 : ℝ) * ∫ x in (0 : ℝ)..(l y), w_tilde x y ^ 2)) +
          fun s ↦ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..(l s), spaceDeriv w_tilde x s ^ 2) +
          fun y ↦ d₂ * dotProduct (X_tilde y) (P_obs *ᵥ X_tilde y)) +
          fun s ↦ (gamma₁ / 2) * w_tilde 0 s ^ 2) =
        observerLyapunov P_obs d₁ d₂ gamma₁ l w_tilde X_tilde := by
      ext s; simp only [Pi.add_apply, observerLyapunov_def]; ring
    rw [heq_V] at hsum
    refine hsum.congr_deriv ?_
    dsimp only [V₁₁', V₁₂', V₂', V₀']
    ring
  refine ⟨htot_deriv, ?_⟩
  have hsub_icc : Icc (0 : ℝ) (l t) ⊆ Icc 0 l_bar := Icc_subset_Icc_right hl_le
  have hp_uhp : ∀ x ∈ Icc (0 : ℝ) (l t), (x, t) ∈ U ∩ halfPlanePos := fun x hx ↦
    ⟨hlU ⟨ht, hx.1, hx.2⟩, trivial, ht⟩
  have hw_slice : ContinuousOn (fun x ↦ w_tilde x t) (Icc 0 (l t)) :=
    hu1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ hp_uhp x hx
  have hwx_slice : ContinuousOn (fun x ↦ spaceDeriv w_tilde x t) (Icc 0 (l t)) :=
    (continuousOn_spaceDeriv hU hu1).comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ hp_uhp x hx
  have hwxx_slice : ContinuousOn (fun x ↦ spaceDeriv2 w_tilde x t) (Icc 0 (l t)) :=
    (continuousOn_spaceDeriv2 hU hux1).comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ hp_uhp x hx
  have hG_slice : ContinuousOn (fun x ↦ G x t) (Icc 0 (l t)) := by
    have hQy := ((contDiff_observerKernelQ p lam gamma₁).contDiffOn.partialSnd
      (n := 1) isOpen_univ).continuousOn
    have hQ : ContinuousOn (observerKernelQ p lam gamma₁) univ :=
      (contDiff_observerKernelQ p lam gamma₁).continuous.continuousOn
    exact (continuousOn_const.mul
      (hQy.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ ↦ trivial)).add
      (continuousOn_const.mul
        (hQ.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ ↦ trivial))
  have hw_int : IntervalIntegrable (fun x ↦ w_tilde x t ^ 2) volume 0 (l t) :=
    (hw_slice.pow 2).intervalIntegrable_of_Icc hl_nn
  have hwx_int : IntervalIntegrable (fun x ↦ spaceDeriv w_tilde x t ^ 2) volume 0 (l t) :=
    (hwx_slice.pow 2).intervalIntegrable_of_Icc hl_nn
  have hwxx_int : IntervalIntegrable (fun x ↦ spaceDeriv2 w_tilde x t ^ 2) volume 0 (l t) :=
    (hwxx_slice.pow 2).intervalIntegrable_of_Icc hl_nn
  have hG_sq_int : IntervalIntegrable (fun x ↦ G x t ^ 2) volume 0 (l t) :=
    (hG_slice.pow 2).intervalIntegrable_of_Icc hl_nn
  have hG_sq_bound : (∫ x in (0 : ℝ)..(l t), G x t ^ 2) ≤ C_G := by
    have hpt : ∀ x ∈ Icc (0 : ℝ) (l t), G x t ^ 2 ≤
        (p.D * M_ker + (p.a + v_bar) * M_ker) ^ 2 := fun x hx ↦ by
      have hmem : (x, l t) ∈ Icc 0 l_bar ×ˢ Icc 0 l_bar :=
        ⟨hsub_icc hx, ⟨hl_nn, hl_le⟩⟩
      have hb := hbox (x, l t) hmem
      have habs_G : |G x t| ≤ p.D * M_ker + (p.a + v_bar) * M_ker := by
        dsimp only [G, Q]
        calc |p.D * partialSnd (observerKernelQ p lam gamma₁) (x, l t) +
              (p.a - l' t) * observerKernelQ p lam gamma₁ (x, l t)|
            ≤ |p.D * partialSnd (observerKernelQ p lam gamma₁) (x, l t)| +
              |(p.a - l' t) * observerKernelQ p lam gamma₁ (x, l t)| := abs_add_le _ _
          _ = p.D * |partialSnd (observerKernelQ p lam gamma₁) (x, l t)| +
              |p.a - l' t| * |observerKernelQ p lam gamma₁ (x, l t)| := by
              rw [abs_mul, abs_mul, abs_of_pos hD]
          _ ≤ p.D * M_ker + (p.a + v_bar) * M_ker := by
              have hav : |p.a - l' t| ≤ p.a + v_bar := by
                have h1 := abs_sub_le p.a 0 (l' t)
                rw [sub_zero, zero_sub, abs_neg, abs_of_pos ha] at h1
                linarith
              have hv_nn : 0 ≤ p.a + v_bar := by linarith [abs_nonneg (l' t)]
              exact add_le_add
                (mul_le_mul_of_nonneg_left hb.2.2.2.2.2.1 hD.le)
                (mul_le_mul hav hb.2.2.2.1 (abs_nonneg _) hv_nn)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs_G 2
    have hmono := intervalIntegral.integral_mono_on hl_nn hG_sq_int intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    have hnn : 0 ≤ (p.D * M_ker + (p.a + v_bar) * M_ker) ^ 2 := sq_nonneg _
    exact hmono.trans (mul_le_mul_of_nonneg_right hl_le hnn)
  set I_w : ℝ := ∫ x in (0 : ℝ)..(l t), w_tilde x t ^ 2
  set I_wx : ℝ := ∫ x in (0 : ℝ)..(l t), spaceDeriv w_tilde x t ^ 2
  set I_wxx : ℝ := ∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_tilde x t ^ 2
  set X_sq : ℝ := ∑ i : Fin 2, X_tilde t i ^ 2
  have hIw_nn : 0 ≤ I_w := intervalIntegral.integral_nonneg hl_nn fun _ _ ↦ sq_nonneg _
  have hIwx_nn : 0 ≤ I_wx := intervalIntegral.integral_nonneg hl_nn fun _ _ ↦ sq_nonneg _
  have hIwxx_nn : 0 ≤ I_wxx := intervalIntegral.integral_nonneg hl_nn fun _ _ ↦ sq_nonneg _
  have hX_nn : 0 ≤ X_sq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hibp_wwxx : (∫ x in (0 : ℝ)..(l t), w_tilde x t * spaceDeriv2 w_tilde x t) =
      w_tilde (l t) t * spaceDeriv w_tilde (l t) t - gamma₁ * w_tilde 0 t ^ 2 - I_wx := by
    have h := intervalIntegral.integral_mul_deriv2_eq_of_nonneg hl_nn hw_slice hwx_slice
      (fun x hx ↦ hasDerivAt_spaceDeriv hU hu1 (hp_uhp x (Ioo_subset_Icc_self hx)))
      (fun x hx ↦ hasDerivAt_spaceDeriv2 hU hux1 (hp_uhp x (Ioo_subset_Icc_self hx)))
      (hwxx_slice.intervalIntegrable_of_Icc hl_nn)
    rw [hbc0 t ht hl_nn] at h
    linarith [show w_tilde 0 t * (gamma₁ * w_tilde 0 t) = gamma₁ * w_tilde 0 t ^ 2 by ring]
  have hibp_wwx : (∫ x in (0 : ℝ)..(l t), w_tilde x t * spaceDeriv w_tilde x t) =
      (w_tilde (l t) t ^ 2 - w_tilde 0 t ^ 2) / 2 := by
    have hd : ∀ x ∈ uIcc (0 : ℝ) (l t),
        HasDerivAt (fun y ↦ w_tilde y t ^ 2 / 2) (w_tilde x t * spaceDeriv w_tilde x t) x := by
      intro x hx
      rw [uIcc_of_le hl_nn] at hx
      have h1 := hasDerivAt_spaceDeriv hU hu1 (hp_uhp x hx)
      refine ((h1.pow 2).div_const 2).congr_deriv ?_
      ring
    have hint : IntervalIntegrable (fun x ↦ w_tilde x t * spaceDeriv w_tilde x t) volume 0 (l t) :=
      (hw_slice.mul hwx_slice).intervalIntegrable_of_Icc hl_nn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    ring
  have hint_w_wt : (∫ x in (0 : ℝ)..(l t), w_tilde x t * timeDeriv w_tilde x t) =
      p.D * (w_tilde (l t) t * spaceDeriv w_tilde (l t) t - gamma₁ * w_tilde 0 t ^ 2 - I_wx) -
        p.a * ((w_tilde (l t) t ^ 2 - w_tilde 0 t ^ 2) / 2) -
        (p.g + lam) * I_w +
        w_tilde (l t) t * ∫ x in (0 : ℝ)..(l t), w_tilde x t * G x t := by
    have hcongr : (∫ x in (0 : ℝ)..(l t), w_tilde x t * timeDeriv w_tilde x t) =
        ∫ x in (0 : ℝ)..(l t),
          (p.D * (w_tilde x t * spaceDeriv2 w_tilde x t) -
            p.a * (w_tilde x t * spaceDeriv w_tilde x t) -
            (p.g + lam) * (w_tilde x t ^ 2) +
            w_tilde (l t) t * (w_tilde x t * G x t)) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hl_nn] at hx
      rw [hpde (x, t) ⟨ht, hx.1, hx.2⟩]
      dsimp only [G, Q]
      simp only [Function.uncurry_def]
      ring
    have hi1 : IntervalIntegrable (fun x ↦ p.D * (w_tilde x t * spaceDeriv2 w_tilde x t))
        volume 0 (l t) := ((hw_slice.mul hwxx_slice).const_mul p.D).intervalIntegrable_of_Icc hl_nn
    have hi2 : IntervalIntegrable (fun x ↦ p.a * (w_tilde x t * spaceDeriv w_tilde x t))
        volume 0 (l t) := ((hw_slice.mul hwx_slice).const_mul p.a).intervalIntegrable_of_Icc hl_nn
    have hi3 : IntervalIntegrable (fun x ↦ (p.g + lam) * (w_tilde x t ^ 2))
        volume 0 (l t) := ((hw_slice.pow 2).const_mul (p.g + lam)).intervalIntegrable_of_Icc hl_nn
    have hi4 : IntervalIntegrable (fun x ↦ w_tilde (l t) t * (w_tilde x t * G x t))
        volume 0 (l t) :=
      ((hw_slice.mul hG_slice).const_mul (w_tilde (l t) t)).intervalIntegrable_of_Icc hl_nn
    rw [hcongr, intervalIntegral.integral_add ((hi1.sub hi2).sub hi3) hi4,
      intervalIntegral.integral_sub (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hibp_wwxx, hibp_wwx]
  have hint_wxx_wt : (∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_tilde x t * timeDeriv w_tilde x t) =
      p.D * I_wxx -
        p.a * (∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_tilde x t * spaceDeriv w_tilde x t) -
        (p.g + lam) * (w_tilde (l t) t * spaceDeriv w_tilde (l t) t - gamma₁ * w_tilde 0 t ^ 2 -
          I_wx) +
        w_tilde (l t) t * ∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_tilde x t * G x t := by
    have hcongr : (∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_tilde x t * timeDeriv w_tilde x t) =
        ∫ x in (0 : ℝ)..(l t),
          (p.D * (spaceDeriv2 w_tilde x t ^ 2) -
            p.a * (spaceDeriv2 w_tilde x t * spaceDeriv w_tilde x t) -
            (p.g + lam) * (w_tilde x t * spaceDeriv2 w_tilde x t) +
            w_tilde (l t) t * (spaceDeriv2 w_tilde x t * G x t)) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hl_nn] at hx
      rw [hpde (x, t) ⟨ht, hx.1, hx.2⟩]
      dsimp only [G, Q]
      simp only [Function.uncurry_def]
      ring
    have hi1 : IntervalIntegrable (fun x ↦ p.D * (spaceDeriv2 w_tilde x t ^ 2))
        volume 0 (l t) := ((hwxx_slice.pow 2).const_mul p.D).intervalIntegrable_of_Icc hl_nn
    have hi2 : IntervalIntegrable (fun x ↦ p.a * (spaceDeriv2 w_tilde x t * spaceDeriv w_tilde x t))
        volume 0 (l t) := ((hwxx_slice.mul hwx_slice).const_mul p.a).intervalIntegrable_of_Icc hl_nn
    have hi3 : IntervalIntegrable (fun x ↦ (p.g + lam) * (w_tilde x t * spaceDeriv2 w_tilde x t))
        volume 0 (l t) :=
      ((hw_slice.mul hwxx_slice).const_mul (p.g + lam)).intervalIntegrable_of_Icc hl_nn
    have hi4 : IntervalIntegrable (fun x ↦ w_tilde (l t) t * (spaceDeriv2 w_tilde x t * G x t))
        volume 0 (l t) :=
      ((hwxx_slice.mul hG_slice).const_mul (w_tilde (l t) t)).intervalIntegrable_of_Icc hl_nn
    rw [hcongr, intervalIntegral.integral_add ((hi1.sub hi2).sub hi3) hi4,
      intervalIntegral.integral_sub (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hibp_wwxx]
  have hinterface : timeDeriv w_tilde (l t) t + l' t * spaceDeriv w_tilde (l t) t =
      dotProduct (Matrix.vecMul (plantH p) (observerErrorMat p l₁ l₂)) (X_tilde t) := by
    have hl_cd := contDiffOn_one_of_hasDerivWithinAt_Ici' hl_deriv hl'_cont
    obtain ⟨A, B, t₁, t₂, hA, hB, ht₁₂, ht_mem, ht_sub, _, hrect, hl_maps⟩ :=
      exists_moving_rect_Ici hU hlU hl_cd.continuousOn ht hl_nn
    have hchain := hasDerivWithinAt_comp_moving_interface_Icc
      (w := w_tilde) (wx := spaceDeriv w_tilde) (wt := timeDeriv w_tilde)
      ((continuousOn_spaceDeriv hU hu1).mono hrect)
      ((continuousOn_timeDeriv hU hu1).mono hrect)
      (fun x hx s hs ↦ (hasDerivAt_spaceDeriv hU hu1 (hrect ⟨hx, hs⟩)).hasDerivWithinAt)
      (fun x hx s hs ↦ (hasDerivWithinAt_timeDeriv hU hu1 (hrect ⟨hx, hs⟩)).mono ht_sub)
      hl_maps ht_mem ((hl_deriv t ht).mono ht_sub)
    have hX_dot : HasDerivWithinAt (fun s ↦ dotProduct (plantH p) (X_tilde s))
        (dotProduct (Matrix.vecMul (plantH p) (observerErrorMat p l₁ l₂)) (X_tilde t))
        (Icc t₁ t₂) t := by
      have h0 := hasDerivWithinAt_const t (Icc t₁ t₂) (plantH p 0)
      have h1 := hasDerivWithinAt_const t (Icc t₁ t₂) (plantH p 1)
      have hX0 : HasDerivWithinAt (fun s ↦ X_tilde s 0)
          ((observerErrorMat p l₁ l₂ *ᵥ X_tilde t) 0) (Icc t₁ t₂) t := by
        simpa [Function.comp_def] using
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
            (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t ((hode t ht).mono ht_sub)
      have hX1 : HasDerivWithinAt (fun s ↦ X_tilde s 1)
          ((observerErrorMat p l₁ l₂ *ᵥ X_tilde t) 1) (Icc t₁ t₂) t := by
        simpa [Function.comp_def] using
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
            (1 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t ((hode t ht).mono ht_sub)
      have hsum := (h0.mul hX0).add (h1.mul hX1)
      have heq1 : (((fun _ : ℝ ↦ plantH p 0) * fun s ↦ X_tilde s 0) +
          (fun _ : ℝ ↦ plantH p 1) * fun s ↦ X_tilde s 1) =
          fun s ↦ dotProduct (plantH p) (X_tilde s) := by
        ext s; simp only [Pi.add_apply, Pi.mul_apply, dotProduct, Fin.sum_univ_two]
      rw [heq1] at hsum
      refine hsum.congr_deriv ?_
      simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, Fin.sum_univ_two]
      ring
    have hcongr_int : HasDerivWithinAt (fun s ↦ w_tilde (l s) s)
        (dotProduct (Matrix.vecMul (plantH p) (observerErrorMat p l₁ l₂)) (X_tilde t))
        (Icc t₁ t₂) t :=
      hX_dot.congr (fun s hs ↦ hbcL s (ht_sub hs)) (hbcL t ht)
    exact (hchain.derivWithin (uniqueDiffOn_Icc ht₁₂ t ht_mem)).symm.trans
      (hcongr_int.derivWithin (uniqueDiffOn_Icc ht₁₂ t ht_mem))
  have hwL_sq : w_tilde (l t) t ^ 2 ≤ H_sq * X_sq := by
    rw [hbcL t ht]
    simpa [H_sq, X_sq] using dotProduct_finTwo_sq_le (plantH p) (X_tilde t)
  have hHA_sq :
      dotProduct (Matrix.vecMul (plantH p) (observerErrorMat p l₁ l₂)) (X_tilde t) ^ 2 ≤
        HA_sq * X_sq := by
    simpa [HA_sq, X_sq] using
      dotProduct_finTwo_sq_le (Matrix.vecMul (plantH p) (observerErrorMat p l₁ l₂)) (X_tilde t)
  have hagmon_wxL : spaceDeriv w_tilde (l t) t ^ 2 ≤
      2 * gamma₁ ^ 2 * w_tilde 0 t ^ 2 + 2 * l_bar * I_wxx := by
    have hag := intervalIntegral.sq_right_le_two_mul_left_add_two_mul_integral_deriv_sq hl_nn
      hwx_slice
      (fun x hx ↦ hasDerivAt_spaceDeriv2 hU hux1 (hp_uhp x (Ioo_subset_Icc_self hx)))
      (hwxx_slice.intervalIntegrable_of_Icc hl_nn)
      ((hwxx_slice.pow 2).intervalIntegrable_of_Icc hl_nn)
    rw [hbc0 t ht hl_nn] at hag
    have h0sq : (gamma₁ * w_tilde 0 t) ^ 2 = gamma₁ ^ 2 * w_tilde 0 t ^ 2 := by ring
    have hlen : 2 * l t * I_wxx ≤ 2 * l_bar * I_wxx :=
      mul_le_mul_of_nonneg_right (by linarith only [hl_le]) hIwxx_nn
    linarith only [hag, h0sq, hlen]
  have hy1 : d₁ * p.D * (w_tilde (l t) t * spaceDeriv w_tilde (l t) t) ≤
      (p.D / (32 * l_bar)) * spaceDeriv w_tilde (l t) t ^ 2 +
        8 * l_bar * d₁ ^ 2 * p.D * w_tilde (l t) t ^ 2 := by
    have hsq := sq_nonneg (spaceDeriv w_tilde (l t) t - 16 * l_bar * d₁ * w_tilde (l t) t)
    have hpos : 0 < 32 * l_bar := by positivity
    have hmul : (d₁ * p.D * (w_tilde (l t) t * spaceDeriv w_tilde (l t) t)) * (32 * l_bar) ≤
        p.D * spaceDeriv w_tilde (l t) t ^ 2 +
          256 * l_bar ^ 2 * d₁ ^ 2 * p.D * w_tilde (l t) t ^ 2 := by
      nlinarith only [hsq, hD]
    have hrhs : ((p.D / (32 * l_bar)) * spaceDeriv w_tilde (l t) t ^ 2 +
        8 * l_bar * d₁ ^ 2 * p.D * w_tilde (l t) t ^ 2) * (32 * l_bar) =
        p.D * spaceDeriv w_tilde (l t) t ^ 2 +
          256 * l_bar ^ 2 * d₁ ^ 2 * p.D * w_tilde (l t) t ^ 2 := by
      field_simp [hl_bar.ne']; ring
    exact le_of_mul_le_mul_right (hmul.trans_eq hrhs.symm) hpos
  have hy2 :
      dotProduct (Matrix.vecMul (plantH p) (observerErrorMat p l₁ l₂)) (X_tilde t) *
          spaceDeriv w_tilde (l t) t ≤
        (p.D / (32 * l_bar)) * spaceDeriv w_tilde (l t) t ^ 2 +
          (8 * l_bar / p.D) *
            dotProduct (Matrix.vecMul (plantH p) (observerErrorMat p l₁ l₂)) (X_tilde t) ^ 2 := by
    set a₀ := dotProduct (Matrix.vecMul (plantH p) (observerErrorMat p l₁ l₂)) (X_tilde t)
    set b₀ := spaceDeriv w_tilde (l t) t
    have hsq := sq_nonneg (p.D * b₀ - 16 * l_bar * a₀)
    have hden : 0 < 32 * l_bar * p.D := by positivity
    have hmul : (a₀ * b₀) * (32 * l_bar * p.D) ≤
        p.D ^ 2 * b₀ ^ 2 + 256 * l_bar ^ 2 * a₀ ^ 2 := by nlinarith only [hsq]
    have hrhs : ((p.D / (32 * l_bar)) * b₀ ^ 2 + (8 * l_bar / p.D) * a₀ ^ 2) *
        (32 * l_bar * p.D) = p.D ^ 2 * b₀ ^ 2 + 256 * l_bar ^ 2 * a₀ ^ 2 := by
      field_simp [hl_bar.ne', hD.ne']; ring
    exact le_of_mul_le_mul_right (hmul.trans_eq hrhs.symm) hden
  have hy3 : (p.g + lam) * (w_tilde (l t) t * spaceDeriv w_tilde (l t) t) ≤
      (p.D / (32 * l_bar)) * spaceDeriv w_tilde (l t) t ^ 2 +
        (8 * l_bar * (p.g + lam) ^ 2 / p.D) * w_tilde (l t) t ^ 2 := by
    set a₀ := (p.g + lam) * w_tilde (l t) t
    set b₀ := spaceDeriv w_tilde (l t) t
    have hsq := sq_nonneg (p.D * b₀ - 16 * l_bar * a₀)
    have hden : 0 < 32 * l_bar * p.D := by positivity
    have hmul : ((p.g + lam) * (w_tilde (l t) t * spaceDeriv w_tilde (l t) t)) *
        (32 * l_bar * p.D) ≤ p.D ^ 2 * b₀ ^ 2 + 256 * l_bar ^ 2 * a₀ ^ 2 := by
      dsimp only [a₀, b₀]; nlinarith only [hsq]
    have hrhs : ((p.D / (32 * l_bar)) * b₀ ^ 2 +
        (8 * l_bar * (p.g + lam) ^ 2 / p.D) * w_tilde (l t) t ^ 2) * (32 * l_bar * p.D) =
        p.D ^ 2 * b₀ ^ 2 + 256 * l_bar ^ 2 * a₀ ^ 2 := by
      dsimp only [a₀]; field_simp [hl_bar.ne', hD.ne']; ring
    exact le_of_mul_le_mul_right (hmul.trans_eq hrhs.symm) hden
  have hy_adv : p.a * (∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_tilde x t * spaceDeriv w_tilde x t) ≤
      (p.D / 8) * I_wxx + (2 * p.a ^ 2 / p.D) * I_wx := by
    have hpt : ∀ x ∈ Icc (0 : ℝ) (l t),
        p.a * (spaceDeriv2 w_tilde x t * spaceDeriv w_tilde x t) ≤
          (p.D / 8) * spaceDeriv2 w_tilde x t ^ 2 +
            (2 * p.a ^ 2 / p.D) * spaceDeriv w_tilde x t ^ 2 := fun x _ ↦ by
      have hsq := sq_nonneg (p.D * spaceDeriv2 w_tilde x t - 4 * p.a * spaceDeriv w_tilde x t)
      have hden : 0 < 8 * p.D := by positivity
      have hmul : (p.a * (spaceDeriv2 w_tilde x t * spaceDeriv w_tilde x t)) * (8 * p.D) ≤
          p.D ^ 2 * spaceDeriv2 w_tilde x t ^ 2 + 16 * p.a ^ 2 * spaceDeriv w_tilde x t ^ 2 := by
        nlinarith only [hsq]
      have hrhs : ((p.D / 8) * spaceDeriv2 w_tilde x t ^ 2 +
          (2 * p.a ^ 2 / p.D) * spaceDeriv w_tilde x t ^ 2) * (8 * p.D) =
          p.D ^ 2 * spaceDeriv2 w_tilde x t ^ 2 + 16 * p.a ^ 2 * spaceDeriv w_tilde x t ^ 2 := by
        field_simp [hD.ne']; ring
      exact le_of_mul_le_mul_right (hmul.trans_eq hrhs.symm) hden
    have hi_lhs : IntervalIntegrable
        (fun x ↦ p.a * (spaceDeriv2 w_tilde x t * spaceDeriv w_tilde x t)) volume 0 (l t) :=
      ((hwxx_slice.mul hwx_slice).const_mul p.a).intervalIntegrable_of_Icc hl_nn
    have hi_rhs : IntervalIntegrable
        (fun x ↦ (p.D / 8) * spaceDeriv2 w_tilde x t ^ 2 +
          (2 * p.a ^ 2 / p.D) * spaceDeriv w_tilde x t ^ 2) volume 0 (l t) :=
      ((hwxx_int.const_mul (p.D / 8)).add (hwx_int.const_mul (2 * p.a ^ 2 / p.D)))
    have hmono := intervalIntegral.integral_mono_on hl_nn hi_lhs hi_rhs hpt
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hwxx_int.const_mul _) (hwx_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    exact hmono
  have hy_G1 : d₁ * (w_tilde (l t) t * ∫ x in (0 : ℝ)..(l t), w_tilde x t * G x t) ≤
      (d₁ * (p.g + lam) / 2) * I_w + (d₁ / (2 * (p.g + lam)) * C_G) * w_tilde (l t) t ^ 2 := by
    have hgl : 0 < p.g + lam := by positivity
    have hden : 0 < 2 * (p.g + lam) := by positivity
    have hpt : ∀ x ∈ Icc (0 : ℝ) (l t),
        w_tilde (l t) t * (w_tilde x t * G x t) ≤
          ((p.g + lam) / 2) * w_tilde x t ^ 2 +
            (1 / (2 * (p.g + lam))) * (w_tilde (l t) t ^ 2 * G x t ^ 2) := fun x _ ↦ by
      have hsq := sq_nonneg ((p.g + lam) * w_tilde x t - w_tilde (l t) t * G x t)
      have hmul : (w_tilde (l t) t * (w_tilde x t * G x t)) * (2 * (p.g + lam)) ≤
          (p.g + lam) ^ 2 * w_tilde x t ^ 2 + w_tilde (l t) t ^ 2 * G x t ^ 2 := by
        nlinarith only [hsq]
      have hrhs : (((p.g + lam) / 2) * w_tilde x t ^ 2 +
          (1 / (2 * (p.g + lam))) * (w_tilde (l t) t ^ 2 * G x t ^ 2)) * (2 * (p.g + lam)) =
          (p.g + lam) ^ 2 * w_tilde x t ^ 2 + w_tilde (l t) t ^ 2 * G x t ^ 2 := by
        field_simp [hgl.ne']
      exact le_of_mul_le_mul_right (hmul.trans_eq hrhs.symm) hden
    have hi_lhs : IntervalIntegrable
        (fun x ↦ w_tilde (l t) t * (w_tilde x t * G x t)) volume 0 (l t) :=
      ((hw_slice.mul hG_slice).const_mul (w_tilde (l t) t)).intervalIntegrable_of_Icc hl_nn
    have hi_rhs : IntervalIntegrable
        (fun x ↦ ((p.g + lam) / 2) * w_tilde x t ^ 2 +
          (1 / (2 * (p.g + lam))) * (w_tilde (l t) t ^ 2 * G x t ^ 2)) volume 0 (l t) :=
      (hw_int.const_mul ((p.g + lam) / 2)).add
        ((hG_sq_int.const_mul (w_tilde (l t) t ^ 2)).const_mul (1 / (2 * (p.g + lam))))
    have hmono := intervalIntegral.integral_mono_on hl_nn hi_lhs hi_rhs hpt
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hw_int.const_mul _)
        ((hG_sq_int.const_mul _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hmono
    have hG_term : (1 / (2 * (p.g + lam))) * (w_tilde (l t) t ^ 2 *
        ∫ x in (0 : ℝ)..(l t), G x t ^ 2) ≤
        (1 / (2 * (p.g + lam))) * (w_tilde (l t) t ^ 2 * C_G) := by
      have hnn : 0 ≤ (1 / (2 * (p.g + lam))) * w_tilde (l t) t ^ 2 := by positivity
      exact (mul_assoc _ _ _).symm.trans_le
        ((mul_le_mul_of_nonneg_left hG_sq_bound hnn).trans_eq (mul_assoc _ _ _))
    have hG_assoc : (1 / (2 * (p.g + lam))) * (w_tilde (l t) t ^ 2 * C_G) =
        (1 / (2 * (p.g + lam)) * C_G) * w_tilde (l t) t ^ 2 := by ring
    have hcomb : w_tilde (l t) t * ∫ x in (0 : ℝ)..(l t), w_tilde x t * G x t ≤
        ((p.g + lam) / 2) * I_w + (1 / (2 * (p.g + lam)) * C_G) * w_tilde (l t) t ^ 2 := by
      linarith only [hmono, hG_term, hG_assoc]
    exact (mul_le_mul_of_nonneg_left hcomb hd₁_pos.le).trans_eq (by ring)
  have hy_G2 : -w_tilde (l t) t * ∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_tilde x t * G x t ≤
      (p.D / 8) * I_wxx + (2 / p.D * C_G) * w_tilde (l t) t ^ 2 := by
    have hden : 0 < 8 * p.D := by positivity
    have hpt : ∀ x ∈ Icc (0 : ℝ) (l t),
        (-w_tilde (l t) t) * (spaceDeriv2 w_tilde x t * G x t) ≤
          (p.D / 8) * spaceDeriv2 w_tilde x t ^ 2 +
            (2 / p.D) * (w_tilde (l t) t ^ 2 * G x t ^ 2) := fun x _ ↦ by
      have hsq := sq_nonneg (p.D * spaceDeriv2 w_tilde x t + 4 * w_tilde (l t) t * G x t)
      have hmul : ((-w_tilde (l t) t) * (spaceDeriv2 w_tilde x t * G x t)) * (8 * p.D) ≤
          p.D ^ 2 * spaceDeriv2 w_tilde x t ^ 2 + 16 * (w_tilde (l t) t ^ 2 * G x t ^ 2) := by
        nlinarith only [hsq]
      have hrhs : ((p.D / 8) * spaceDeriv2 w_tilde x t ^ 2 +
          (2 / p.D) * (w_tilde (l t) t ^ 2 * G x t ^ 2)) * (8 * p.D) =
          p.D ^ 2 * spaceDeriv2 w_tilde x t ^ 2 + 16 * (w_tilde (l t) t ^ 2 * G x t ^ 2) := by
        field_simp [hD.ne']; ring
      exact le_of_mul_le_mul_right (hmul.trans_eq hrhs.symm) hden
    have hi_lhs : IntervalIntegrable
        (fun x ↦ (-w_tilde (l t) t) * (spaceDeriv2 w_tilde x t * G x t)) volume 0 (l t) :=
      ((hwxx_slice.mul hG_slice).const_mul (-w_tilde (l t) t)).intervalIntegrable_of_Icc hl_nn
    have hi_rhs : IntervalIntegrable
        (fun x ↦ (p.D / 8) * spaceDeriv2 w_tilde x t ^ 2 +
          (2 / p.D) * (w_tilde (l t) t ^ 2 * G x t ^ 2)) volume 0 (l t) :=
      (hwxx_int.const_mul (p.D / 8)).add
        ((hG_sq_int.const_mul (w_tilde (l t) t ^ 2)).const_mul (2 / p.D))
    have hmono := intervalIntegral.integral_mono_on hl_nn hi_lhs hi_rhs hpt
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hwxx_int.const_mul _)
        ((hG_sq_int.const_mul _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hmono
    have hG_term : (2 / p.D) * (w_tilde (l t) t ^ 2 * ∫ x in (0 : ℝ)..(l t), G x t ^ 2) ≤
        (2 / p.D) * (w_tilde (l t) t ^ 2 * C_G) := by
      have hnn : 0 ≤ (2 / p.D) * w_tilde (l t) t ^ 2 := by positivity
      exact (mul_assoc _ _ _).symm.trans_le
        ((mul_le_mul_of_nonneg_left hG_sq_bound hnn).trans_eq (mul_assoc _ _ _))
    have hG_assoc : (2 / p.D) * (w_tilde (l t) t ^ 2 * C_G) =
        (2 / p.D * C_G) * w_tilde (l t) t ^ 2 := by ring
    linarith only [hmono, hG_term, hG_assoc]
  have hv_le : -v_bar ≤ l' t ∧ l' t ≤ v_bar := abs_le.mp hv_abs
  have hlt_wxL : -(1 / 2 : ℝ) * l' t * spaceDeriv w_tilde (l t) t ^ 2 ≤
      (p.D / (16 * l_bar)) * spaceDeriv w_tilde (l t) t ^ 2 := by
    have hhalf : (1 / 2 : ℝ) * (p.D / (8 * l_bar)) = p.D / (16 * l_bar) := by ring
    have h1 : -(1 / 2 : ℝ) * l' t ≤ p.D / (16 * l_bar) := by
      linarith only [hv_le.1, hv_bar1, hhalf]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hlt_wL : (1 / 2 : ℝ) * d₁ * w_tilde (l t) t ^ 2 * l' t -
      d₁ * p.a * (w_tilde (l t) t ^ 2 / 2) ≤
      (d₁ * (v_bar + p.a) / 2) * w_tilde (l t) t ^ 2 := by
    have h1 : (1 / 2 : ℝ) * d₁ * l' t - d₁ * p.a / 2 ≤ d₁ * (v_bar + p.a) / 2 := by
      nlinarith only [hd₁_pos, hv_le.2, ha]
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (w_tilde (l t) t))
    linarith only [h2]
  have hw0_coeff : -d₁ * (p.D * gamma₁ - p.a / 2) * w_tilde 0 t ^ 2 ≤
      -d₁ * (p.a / 2) * w_tilde 0 t ^ 2 := by
    have h1 : -d₁ * (p.D * gamma₁ - p.a / 2) ≤ -d₁ * (p.a / 2) := by
      nlinarith only [hd₁_pos, hDgamma₁]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hwxL_tot : (5 / 32 : ℝ) * (p.D / l_bar) * spaceDeriv w_tilde (l t) t ^ 2 ≤
      (5 / 16 : ℝ) * (p.D * gamma₁ ^ 2 / l_bar) * w_tilde 0 t ^ 2 +
        (5 / 16 : ℝ) * p.D * I_wxx := by
    have hmul :=
      mul_le_mul_of_nonneg_left hagmon_wxL (by positivity : 0 ≤ (5 / 32 : ℝ) * (p.D / l_bar))
    have heq1 : (5 / 32 : ℝ) * (p.D / l_bar) * (2 * gamma₁ ^ 2 * w_tilde 0 t ^ 2 +
        2 * l_bar * I_wxx) =
        (5 / 16 : ℝ) * (p.D * gamma₁ ^ 2 / l_bar) * w_tilde 0 t ^ 2 +
          (5 / 16 : ℝ) * p.D * I_wxx := by
      field_simp [hl_bar.ne']; ring
    linarith only [hmul, heq1]
  have hd₁_0_bound : -d₁ * (p.a / 2) * w_tilde 0 t ^ 2 +
      (5 / 16 : ℝ) * (p.D * gamma₁ ^ 2 / l_bar) * w_tilde 0 t ^ 2 ≤
      -α₁ * ((gamma₁ / 2) * w_tilde 0 t ^ 2) := by
    have h1 : (5 / 16 : ℝ) * (p.D * gamma₁ ^ 2 / l_bar) + 1 ≤ d₁ * (p.a / 2) :=
      (div_le_iff₀ (half_pos ha)).mp hd₁_0
    have h2 : α₁ * (gamma₁ / 2) ≤ 1 := by
      have ha1 : α₁ ≤ 2 / gamma₁ :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have ha2 : α₁ * gamma₁ ≤ 2 := (le_div_iff₀ hgamma₁_pos).mp ha1
      linarith only [ha2]
    have h3 : -d₁ * (p.a / 2) + (5 / 16 : ℝ) * (p.D * gamma₁ ^ 2 / l_bar) ≤
        -α₁ * (gamma₁ / 2) := by linarith only [h1, h2]
    have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (w_tilde 0 t))
    linarith only [h4]
  have hd₁_x_bound : -(d₁ * p.D) * I_wx + (2 * p.a ^ 2 / p.D) * I_wx ≤
      -α₁ * ((1 / 2 : ℝ) * I_wx) := by
    have h1 : (2 * p.a ^ 2 / p.D) + 1 / 2 ≤ d₁ * p.D := (div_le_iff₀ hD).mp hd₁_x
    have ha1 : α₁ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : -(d₁ * p.D) + (2 * p.a ^ 2 / p.D) ≤ -α₁ * (1 / 2 : ℝ) := by linarith only [h1, ha1]
    have h3 := mul_le_mul_of_nonneg_right h2 hIwx_nn
    linarith only [h3]
  have hw_bound : -(d₁ * (p.g + lam)) * I_w + (d₁ * (p.g + lam) / 2) * I_w ≤
      -α₁ * ((1 / 2 : ℝ) * d₁ * I_w) := by
    have ha1 : α₁ ≤ p.g + lam := min_le_left _ _
    have h1 : α₁ * ((1 / 2 : ℝ) * d₁ * I_w) ≤ (p.g + lam) * ((1 / 2 : ℝ) * d₁ * I_w) :=
      mul_le_mul_of_nonneg_right ha1 (by positivity)
    linarith only [h1]
  have hdot_eq : dotProduct (X_tilde t) (X_tilde t) = X_sq := by
    simp only [dotProduct, X_sq, Fin.sum_univ_two, sq]
  have hQ_bound : -d₂ * dotProduct (X_tilde t) (Q_obs *ᵥ X_tilde t) ≤ -d₂ * q_min * X_sq := by
    have hray := hQ_pos.isHermitian.minEigenvalue_mul_dotProduct_le (X_tilde t)
    rw [hdot_eq] at hray
    dsimp only [q_min]
    exact (mul_le_mul_of_nonpos_left hray (neg_nonpos.mpr hd₂_pos.le)).trans_eq (by ring)
  have hP_bound : α₁ * (d₂ * dotProduct (X_tilde t) (P_obs *ᵥ X_tilde t)) ≤
      (1 / 2 : ℝ) * (d₂ * q_min) * X_sq := by
    have hray := hP_pos.isHermitian.dotProduct_le_maxEigenvalue_mul (X_tilde t)
    rw [hdot_eq] at hray
    have ha1 : α₁ ≤ q_min / (2 * p_max) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have ha2 : α₁ * (2 * p_max) ≤ q_min := (le_div_iff₀ (by positivity)).mp ha1
    have h1 : α₁ * (d₂ * dotProduct (X_tilde t) (P_obs *ᵥ X_tilde t)) ≤
        α₁ * (d₂ * (p_max * X_sq)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hray hd₂_pos.le) hα₁_pos.le
    have h2 : α₁ * (d₂ * (p_max * X_sq)) ≤ (1 / 2 : ℝ) * (d₂ * q_min) * X_sq := by
      have h3 : 2 * (α₁ * (d₂ * (p_max * X_sq))) ≤ d₂ * q_min * X_sq := by
        calc 2 * (α₁ * (d₂ * (p_max * X_sq)))
            = (α₁ * (2 * p_max)) * (d₂ * X_sq) := by ring
          _ ≤ q_min * (d₂ * X_sq) := mul_le_mul_of_nonneg_right ha2 (by positivity)
          _ = d₂ * q_min * X_sq := by ring
      linarith only [h3]
    exact h1.trans h2
  have hX_cancel : C_X * X_sq - d₂ * q_min * X_sq ≤
      -α₁ * (d₂ * dotProduct (X_tilde t) (P_obs *ᵥ X_tilde t)) := by
    have hd2q : d₂ * q_min = 2 * C_X + q_min := by
      dsimp only [d₂]
      field_simp [hq_min.ne']
    have h1 : C_X - d₂ * q_min ≤ -(1 / 2 : ℝ) * (d₂ * q_min) := by
      linarith only [hd2q, hq_min]
    have h2 := mul_le_mul_of_nonneg_right h1 hX_nn
    linarith only [h2, hP_bound]
  have hwL_all :
      (8 * l_bar * d₁ ^ 2 * p.D + d₁ * (v_bar + p.a) / 2 +
        (d₁ / (2 * (p.g + lam)) + 2 / p.D) * C_G +
        8 * l_bar * (p.g + lam) ^ 2 / p.D) * w_tilde (l t) t ^ 2 +
      (8 * l_bar / p.D) *
        dotProduct (Matrix.vecMul (plantH p) (observerErrorMat p l₁ l₂)) (X_tilde t) ^ 2 ≤
      C_X * X_sq := by
    have hc1 : 0 ≤ 8 * l_bar * d₁ ^ 2 * p.D + d₁ * (v_bar + p.a) / 2 +
        (d₁ / (2 * (p.g + lam)) + 2 / p.D) * C_G +
        8 * l_bar * (p.g + lam) ^ 2 / p.D := by
      have : 0 ≤ v_bar := hv_bar_nn
      dsimp [C_G]; positivity
    have hc2 : 0 ≤ 8 * l_bar / p.D := by positivity
    dsimp only [C_X]
    have hm1 := mul_le_mul_of_nonneg_left hwL_sq hc1
    have hm2 := mul_le_mul_of_nonneg_left hHA_sq hc2
    linarith only [hm1, hm2]
  have hgl_w0 : 0 ≤ (p.g + lam) * gamma₁ * w_tilde 0 t ^ 2 := by positivity
  have hgl_wx : 0 ≤ (p.g + lam) * I_wx := by positivity
  have hwx_eq : timeDeriv w_tilde (l t) t =
      dotProduct (Matrix.vecMul (plantH p) (observerErrorMat p l₁ l₂)) (X_tilde t) -
        l' t * spaceDeriv w_tilde (l t) t := by linarith only [hinterface]
  have hV11_bound : V₁₁' t ≤
      (p.D / (32 * l_bar)) * spaceDeriv w_tilde (l t) t ^ 2 +
        (8 * l_bar * d₁ ^ 2 * p.D + d₁ * (v_bar + p.a) / 2 +
          (d₁ / (2 * (p.g + lam))) * C_G) * w_tilde (l t) t ^ 2 -
        d₁ * (p.a / 2) * w_tilde 0 t ^ 2 - (d₁ * p.D) * I_wx -
        (d₁ * (p.g + lam)) * I_w + (d₁ * (p.g + lam) / 2) * I_w := by
    dsimp only [V₁₁']
    have heq11 : (1 / 2 : ℝ) * d₁ * w_tilde (l t) t ^ 2 * l' t +
        d₁ * (p.D * (w_tilde (l t) t * spaceDeriv w_tilde (l t) t -
            gamma₁ * w_tilde 0 t ^ 2 - I_wx) -
          p.a * ((w_tilde (l t) t ^ 2 - w_tilde 0 t ^ 2) / 2) -
          (p.g + lam) * I_w +
          w_tilde (l t) t * ∫ x in (0 : ℝ)..(l t), w_tilde x t * G x t) =
        ((1 / 2 : ℝ) * d₁ * w_tilde (l t) t ^ 2 * l' t -
          d₁ * p.a * (w_tilde (l t) t ^ 2 / 2)) +
        d₁ * p.D * (w_tilde (l t) t * spaceDeriv w_tilde (l t) t) -
        d₁ * (p.D * gamma₁ - p.a / 2) * w_tilde 0 t ^ 2 -
        (d₁ * p.D) * I_wx - (d₁ * (p.g + lam)) * I_w +
        d₁ * (w_tilde (l t) t * ∫ x in (0 : ℝ)..(l t), w_tilde x t * G x t) := by ring
    rw [hint_w_wt, heq11]
    linarith only [hlt_wL, hy1, hw0_coeff, hy_G1]
  have hV12_bound : V₁₂' t + V₀' t ≤
      (4 / 32 : ℝ) * (p.D / l_bar) * spaceDeriv w_tilde (l t) t ^ 2 +
        (8 * l_bar * (p.g + lam) ^ 2 / p.D + (2 / p.D) * C_G) * w_tilde (l t) t ^ 2 +
        (8 * l_bar / p.D) *
          dotProduct (Matrix.vecMul (plantH p) (observerErrorMat p l₁ l₂)) (X_tilde t) ^ 2 -
        (3 / 4 : ℝ) * p.D * I_wxx + (2 * p.a ^ 2 / p.D) * I_wx := by
    dsimp only [V₁₂', V₀']
    rw [hbc0 t ht hl_nn, hwx_eq, hint_wxx_wt]
    have hsplit_wx : (1 / 2 : ℝ) * spaceDeriv w_tilde (l t) t ^ 2 * l' t +
        spaceDeriv w_tilde (l t) t *
          (dotProduct (Matrix.vecMul (plantH p) (observerErrorMat p l₁ l₂)) (X_tilde t) -
            l' t * spaceDeriv w_tilde (l t) t) -
        gamma₁ * w_tilde 0 t * timeDeriv w_tilde 0 t -
        (p.D * I_wxx -
          p.a * (∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_tilde x t * spaceDeriv w_tilde x t) -
          (p.g + lam) * (w_tilde (l t) t * spaceDeriv w_tilde (l t) t -
            gamma₁ * w_tilde 0 t ^ 2 - I_wx) +
          w_tilde (l t) t * ∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_tilde x t * G x t) +
        gamma₁ * w_tilde 0 t * timeDeriv w_tilde 0 t =
        -(1 / 2 : ℝ) * l' t * spaceDeriv w_tilde (l t) t ^ 2 +
          dotProduct (Matrix.vecMul (plantH p) (observerErrorMat p l₁ l₂)) (X_tilde t) *
            spaceDeriv w_tilde (l t) t +
          (p.g + lam) * (w_tilde (l t) t * spaceDeriv w_tilde (l t) t) +
          p.a * (∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_tilde x t * spaceDeriv w_tilde x t) +
          (-w_tilde (l t) t * ∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_tilde x t * G x t) -
          p.D * I_wxx - ((p.g + lam) * gamma₁ * w_tilde 0 t ^ 2) - ((p.g + lam) * I_wx) := by ring
    have hcoeff_wx : (p.D / (16 * l_bar)) * spaceDeriv w_tilde (l t) t ^ 2 +
        (p.D / (32 * l_bar)) * spaceDeriv w_tilde (l t) t ^ 2 +
        (p.D / (32 * l_bar)) * spaceDeriv w_tilde (l t) t ^ 2 =
        (4 / 32 : ℝ) * (p.D / l_bar) * spaceDeriv w_tilde (l t) t ^ 2 := by ring
    have hcoeff_wxx : 0 + (p.D / 8) * I_wxx + (p.D / 8) * I_wxx - p.D * I_wxx =
        0 - (3 / 4 : ℝ) * p.D * I_wxx := by ring
    rw [hsplit_wx]
    linarith only [hlt_wxL, hy2, hy3, hy_adv, hy_G2, hgl_w0, hgl_wx, hcoeff_wx, hcoeff_wxx]
  rw [observerLyapunov_def]
  dsimp only [V₂']
  have hcomb_wx : (p.D / (32 * l_bar)) * spaceDeriv w_tilde (l t) t ^ 2 +
      (4 / 32 : ℝ) * (p.D / l_bar) * spaceDeriv w_tilde (l t) t ^ 2 =
      (5 / 32 : ℝ) * (p.D / l_bar) * spaceDeriv w_tilde (l t) t ^ 2 := by ring
  linarith only [hV11_bound, hV12_bound, hcomb_wx, hwxL_tot, hd₁_0_bound, hd₁_x_bound,
    hw_bound, hwL_all, hQ_bound, hX_cancel]

/-- Strengthened Lemma 1 retaining the `-\frac{7}{16} D \|\tilde{w}_{xx}\|^2` dissipation term
used in closed-loop output-feedback stability. -/
theorem observer_lyapunov_decay_with_h2 (p : AxonParams) {l l' : ℝ → ℝ}
    {l_bar v_bar lam gamma₁ l₁ l₂ : ℝ}
    (hl_len : HasBoundedAxonLength l l_bar)
    (hl_spd : HasBoundedGrowthSpeed l l' v_bar)
    (hl'_cont : ContinuousOn l' (Set.Ici 0))
    (hv_bar : v_bar ≤ min (p.D / (8 * l_bar)) ((p.g + lam) / (2 * gamma₁)))
    (hlam : 0 < lam) (hgamma₁ : p.a / p.D ≤ gamma₁)
    {P_obs Q_obs : Matrix (Fin 2) (Fin 2) ℝ}
    (hP_symm : P_obs.IsSymm) (hP_pos : P_obs.PosDef) (hQ_pos : Q_obs.PosDef)
    (hlyap : (observerErrorMat p l₁ l₂)ᵀ * P_obs + P_obs * observerErrorMat p l₁ l₂ = -Q_obs) :
    ∃ d₁ d₂ α₁ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧ 0 < α₁ ∧
      ∀ {w_tilde : ℝ → ℝ → ℝ} {X_tilde : ℝ → Fin 2 → ℝ},
        IsObserverTargetSol p w_tilde X_tilde l l'
          (fun x y ↦ observerKernelQ p lam gamma₁ (x, y)) l₁ l₂ lam gamma₁ →
        ∃ V_tilde' : ℝ → ℝ, ∀ t ≥ 0,
          HasDerivWithinAt (observerLyapunov P_obs d₁ d₂ gamma₁ l w_tilde X_tilde)
            (V_tilde' t) (Set.Ici 0) t ∧
            V_tilde' t ≤ -α₁ * observerLyapunov P_obs d₁ d₂ gamma₁ l w_tilde X_tilde t -
              (7 / 16 : ℝ) * p.D * (∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_tilde x t ^ 2) := by
  obtain ⟨d₁, d₂, α₁, hd₁, hd₂, hα₁, hdec⟩ :=
    observer_lyapunov_decay_with_h2_guarded p hl_len.1 hl_spd.1.le hv_bar hlam hgamma₁
      hP_symm hP_pos hQ_pos hlyap
  refine ⟨d₁, d₂, α₁, hd₁, hd₂, hα₁, ?_⟩
  intro w_tilde X_tilde hsol
  have hstep := fun (t : ℝ) (ht : 0 ≤ t) ↦
    hdec hl_spd.2.1 hl'_cont (isObserverTargetSol_toGuarded hsol) ht
      (hl_len.2 t ht).1 (hl_len.2 t ht).2 (hl_spd.2.2 t ht)
  classical
  refine ⟨fun t ↦ if ht : 0 ≤ t then Classical.choose (hstep t ht) else 0, fun t ht ↦ ?_⟩
  have hcho := Classical.choose_spec (hstep t ht)
  dsimp only
  split_ifs with h
  · exact hcho
  · exact absurd ht h

/-- **Lemma 1**: under bounded axon length `0 < l t ≤ l_bar`, bounded
growth speed `|l' t| ≤ v_bar ≤ min (D / (8 l_bar)) ((g + λ) / (2 γ₁))`, `λ > 0`, `a / D ≤ γ₁`,
and Hurwitz-stable observer error matrix `A - L C`, for sufficiently large `d₁, d₂ > 0` there
exists `α₁ > 0` such that `\dot{\tilde{V}}(t) ≤ -α₁ \tilde{V}(t)` for all `t ≥ 0`. -/
theorem observer_lyapunov_decay (p : AxonParams) {l l' : ℝ → ℝ} {l_bar v_bar lam gamma₁ l₁ l₂ : ℝ}
    (hl_len : HasBoundedAxonLength l l_bar)
    (hl_spd : HasBoundedGrowthSpeed l l' v_bar)
    (hl'_cont : ContinuousOn l' (Set.Ici 0))
    (hv_bar : v_bar ≤ min (p.D / (8 * l_bar)) ((p.g + lam) / (2 * gamma₁)))
    (hlam : 0 < lam) (hgamma₁ : p.a / p.D ≤ gamma₁)
    {P_obs Q_obs : Matrix (Fin 2) (Fin 2) ℝ}
    (hP_symm : P_obs.IsSymm) (hP_pos : P_obs.PosDef) (hQ_pos : Q_obs.PosDef)
    (hlyap : (observerErrorMat p l₁ l₂)ᵀ * P_obs + P_obs * observerErrorMat p l₁ l₂ = -Q_obs) :
    ∃ d₁ d₂ α₁ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧ 0 < α₁ ∧
      ∀ {w_tilde : ℝ → ℝ → ℝ} {X_tilde : ℝ → Fin 2 → ℝ},
        IsObserverTargetSol p w_tilde X_tilde l l'
          (fun x y ↦ observerKernelQ p lam gamma₁ (x, y)) l₁ l₂ lam gamma₁ →
        ∃ V_tilde' : ℝ → ℝ, ∀ t ≥ 0,
          HasDerivWithinAt (observerLyapunov P_obs d₁ d₂ gamma₁ l w_tilde X_tilde)
            (V_tilde' t) (Set.Ici 0) t ∧
            V_tilde' t ≤ -α₁ * observerLyapunov P_obs d₁ d₂ gamma₁ l w_tilde X_tilde t := by
  obtain ⟨d₁, d₂, α₁, hd₁, hd₂, hα₁, hdec⟩ :=
    observer_lyapunov_decay_with_h2 p hl_len hl_spd hl'_cont hv_bar hlam hgamma₁
      hP_symm hP_pos hQ_pos hlyap
  refine ⟨d₁, d₂, α₁, hd₁, hd₂, hα₁, ?_⟩
  intro w_tilde X_tilde htar
  obtain ⟨V', hV'⟩ := hdec htar
  refine ⟨V', fun t ht ↦ ⟨(hV' t ht).1, ?_⟩⟩
  have hnn : 0 ≤ (7 / 16 : ℝ) * p.D * (∫ x in (0 : ℝ)..(l t), spaceDeriv2 w_tilde x t ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) p.hD.le)
      (intervalIntegral.integral_nonneg (hl_len.2 t ht).1.le fun _ _ ↦ sq_nonneg _)
  linarith only [(hV' t ht).2, hnn]

end ObserverLyapunovDecay

/-! ### 3. Theorem 1 and Non-Vacuity Witness -/

section ObserverExponentialStability

private lemma posDef_one_finTwo : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
  simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, star_trivial, ← sq]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
  rcases hne with h0 | h1
  · linarith only [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
  · linarith only [sq_nonneg (x 0), sq_pos_of_ne_zero h1]

/-- Pointwise equivalence between `observerLyapunov` and the target spatial `H¹` plus Euclidean
squared norm at any `s ≥ 0` with `0 ≤ l s ≤ l_bar`. -/
theorem observerLyapunov_sandwich_at (p : AxonParams)
    {P_obs : Matrix (Fin 2) (Fin 2) ℝ} (hP_pos : P_obs.PosDef)
    {d₁ d₂ gamma₁ l_bar : ℝ} (hd₂_pos : 0 < d₂) (hgamma₁_pos : 0 < gamma₁)
    {l : ℝ → ℝ} {w_tilde : ℝ → ℝ → ℝ} {X_tilde : ℝ → Fin 2 → ℝ}
    (hw_reg : IsMovingDomainReg w_tilde l)
    (hbcL_w : ∀ s ≥ 0, w_tilde (l s) s = dotProduct (plantH p) (X_tilde s))
    {s : ℝ} (hs : 0 ≤ s) (hl_nn : 0 ≤ l s) (hl_le : l s ≤ l_bar) :
    let p_min := hP_pos.isHermitian.minEigenvalue
    let p_max := hP_pos.isHermitian.maxEigenvalue
    let H_sq := ∑ i : Fin 2, plantH p i ^ 2
    let c_low := min ((1 / 2 : ℝ) * d₁) (min (1 / 2 : ℝ) (d₂ * p_min))
    let c_high := max ((1 / 2 : ℝ) * d₁)
      (max ((1 / 2 : ℝ) + gamma₁ * l_bar) (d₂ * p_max + gamma₁ * H_sq))
    c_low * (spatialH1NormSq (fun x ↦ w_tilde x s) (l s) + ∑ i : Fin 2, X_tilde s i ^ 2) ≤
      observerLyapunov P_obs d₁ d₂ gamma₁ l w_tilde X_tilde s ∧
    observerLyapunov P_obs d₁ d₂ gamma₁ l w_tilde X_tilde s ≤
      c_high * (spatialH1NormSq (fun x ↦ w_tilde x s) (l s) + ∑ i : Fin 2, X_tilde s i ^ 2) := by
  intro p_min p_max H_sq c_low c_high
  rcases hw_reg with ⟨U_w, hU_w, hlU_w, hw1, _⟩
  have hp_uhp : ∀ x ∈ Icc (0 : ℝ) (l s), (x, s) ∈ U_w ∩ halfPlanePos := fun x hx ↦
    ⟨hlU_w ⟨hs, hx.1, hx.2⟩, trivial, hs⟩
  have hsp_w_eq : spatialH1NormSq (fun x ↦ w_tilde x s) (l s) =
      (∫ x in (0 : ℝ)..(l s), w_tilde x s ^ 2) +
        (∫ x in (0 : ℝ)..(l s), spaceDeriv w_tilde x s ^ 2) := by
    rw [spatialH1NormSq_def]
    have hcongr : (∫ x in (0 : ℝ)..(l s), (w_tilde x s ^ 2 + deriv (fun y ↦ w_tilde y s) x ^ 2)) =
        ∫ x in (0 : ℝ)..(l s), (w_tilde x s ^ 2 + spaceDeriv w_tilde x s ^ 2) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae0 : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := mem_ae_iff.mpr (by simp [measure_singleton])
      have haeL : ∀ᵐ x ∂volume, x ≠ l s := mem_ae_iff.mpr (by simp [measure_singleton])
      filter_upwards [hae0, haeL] with x hx0 hxL hx
      rw [uIoc_of_le hl_nn] at hx
      have hx_ioo : x ∈ Ioo 0 (l s) :=
        ⟨lt_of_le_of_ne hx.1.le (Ne.symm hx0), lt_of_le_of_ne hx.2 hxL⟩
      have hd := hasDerivAt_spaceDeriv hU_w hw1 ⟨hlU_w ⟨hs, hx_ioo.1.le, hx_ioo.2.le⟩, trivial, hs⟩
      rw [hd.deriv]
    have hi1 : IntervalIntegrable (fun x ↦ w_tilde x s ^ 2) volume 0 (l s) :=
      ((hw1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ hp_uhp x hx).pow 2).intervalIntegrable_of_Icc hl_nn
    have hi2 : IntervalIntegrable (fun x ↦ spaceDeriv w_tilde x s ^ 2) volume 0 (l s) :=
      (((continuousOn_spaceDeriv hU_w hw1).comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ hp_uhp x hx).pow 2).intervalIntegrable_of_Icc hl_nn
    rw [hcongr, intervalIntegral.integral_add hi1 hi2]
  set Iw := ∫ x in (0 : ℝ)..(l s), w_tilde x s ^ 2
  set Iwx := ∫ x in (0 : ℝ)..(l s), spaceDeriv w_tilde x s ^ 2
  set Xsq := ∑ i : Fin 2, X_tilde s i ^ 2
  have hIw_nn : 0 ≤ Iw := intervalIntegral.integral_nonneg hl_nn fun _ _ ↦ sq_nonneg _
  have hIwx_nn : 0 ≤ Iwx := intervalIntegral.integral_nonneg hl_nn fun _ _ ↦ sq_nonneg _
  have hXsq_nn : 0 ≤ Xsq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdot_eq : dotProduct (X_tilde s) (X_tilde s) = Xsq := by
    simp only [dotProduct, Xsq, Fin.sum_univ_two, sq]
  have hray1 := (hP_pos.isHermitian.minEigenvalue_mul_dotProduct_le (X_tilde s)).trans_eq'
    (by rw [hdot_eq])
  have hray2 := (hP_pos.isHermitian.dotProduct_le_maxEigenvalue_mul (X_tilde s)).trans_eq
    (by rw [hdot_eq])
  rw [hsp_w_eq, observerLyapunov_def]
  refine ⟨?_, ?_⟩
  · have hc1 : c_low ≤ (1 / 2 : ℝ) * d₁ := min_le_left _ _
    have hc2 : c_low ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hc3 : c_low ≤ d₂ * p_min := (min_le_right _ _).trans (min_le_right _ _)
    have h0_nn : 0 ≤ (gamma₁ / 2) * w_tilde 0 s ^ 2 := by positivity
    have hP_low : d₂ * p_min * Xsq ≤ d₂ * dotProduct (X_tilde s) (P_obs *ᵥ X_tilde s) := by
      dsimp only [p_min]
      exact (mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left hray1 hd₂_pos.le)
    have hm1 : c_low * Iw ≤ (1 / 2 : ℝ) * d₁ * Iw := mul_le_mul_of_nonneg_right hc1 hIw_nn
    have hm2 : c_low * Iwx ≤ (1 / 2 : ℝ) * Iwx := mul_le_mul_of_nonneg_right hc2 hIwx_nn
    have hm3 : c_low * Xsq ≤ d₂ * p_min * Xsq := mul_le_mul_of_nonneg_right hc3 hXsq_nn
    have hlhs : c_low * (Iw + Iwx + Xsq) = c_low * Iw + c_low * Iwx + c_low * Xsq := by ring
    linarith only [hm1, hm2, hm3, h0_nn, hP_low, hlhs]
  · have hw_sl : ContinuousOn (fun x ↦ w_tilde x s) (Icc 0 (l s)) :=
      hw1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ hp_uhp x hx
    have hwx_sl : ContinuousOn (fun x ↦ spaceDeriv w_tilde x s) (Icc 0 (l s)) :=
      (continuousOn_spaceDeriv hU_w hw1).comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ hp_uhp x hx
    have hinc := intervalIntegral.sq_sub_le_sub_mul_integral_deriv_sq hl_nn hw_sl
      (fun x hx ↦ hasDerivAt_spaceDeriv hU_w hw1 (hp_uhp x (Ioo_subset_Icc_self hx)))
      (hwx_sl.intervalIntegrable_of_Icc hl_nn)
      ((hwx_sl.pow 2).intervalIntegrable_of_Icc hl_nn)
    rw [sub_zero] at hinc
    have hwL_sq : w_tilde (l s) s ^ 2 ≤ H_sq * Xsq := by
      rw [hbcL_w s hs]
      simpa [H_sq, Xsq] using dotProduct_finTwo_sq_le (plantH p) (X_tilde s)
    have hw0_sq : w_tilde 0 s ^ 2 ≤ 2 * H_sq * Xsq + 2 * l_bar * Iwx := by
      change (w_tilde (l s) s - w_tilde 0 s) ^ 2 ≤ l s * Iwx at hinc
      have hid : 2 * (w_tilde (l s) s - w_tilde 0 s) ^ 2 + 2 * w_tilde (l s) s ^ 2 -
          w_tilde 0 s ^ 2 = (2 * w_tilde (l s) s - w_tilde 0 s) ^ 2 := by ring
      have hsq := sq_nonneg (2 * w_tilde (l s) s - w_tilde 0 s)
      have hlen : l s * Iwx ≤ l_bar * Iwx := mul_le_mul_of_nonneg_right hl_le hIwx_nn
      linarith only [hinc, hwL_sq, hid, hsq, hlen]
    have hc1 : (1 / 2 : ℝ) * d₁ ≤ c_high := le_max_left _ _
    have hc2 : (1 / 2 : ℝ) + gamma₁ * l_bar ≤ c_high :=
      le_max_of_le_right (le_max_left _ _)
    have hc3 : d₂ * p_max + gamma₁ * H_sq ≤ c_high :=
      le_max_of_le_right (le_max_right _ _)
    have hP_up : d₂ * dotProduct (X_tilde s) (P_obs *ᵥ X_tilde s) ≤ d₂ * p_max * Xsq := by
      dsimp only [p_max]
      exact (mul_le_mul_of_nonneg_left hray2 hd₂_pos.le).trans_eq (mul_assoc _ _ _).symm
    have h0_up : (gamma₁ / 2) * w_tilde 0 s ^ 2 ≤
        (gamma₁ * H_sq) * Xsq + (gamma₁ * l_bar) * Iwx := by
      have hm := mul_le_mul_of_nonneg_left hw0_sq (half_pos hgamma₁_pos).le
      have hr : (gamma₁ / 2) * (2 * H_sq * Xsq + 2 * l_bar * Iwx) =
          (gamma₁ * H_sq) * Xsq + (gamma₁ * l_bar) * Iwx := by ring
      linarith only [hm, hr]
    have hm1 : (1 / 2 : ℝ) * d₁ * Iw ≤ c_high * Iw := mul_le_mul_of_nonneg_right hc1 hIw_nn
    have hm2 : ((1 / 2 : ℝ) + gamma₁ * l_bar) * Iwx ≤ c_high * Iwx :=
      mul_le_mul_of_nonneg_right hc2 hIwx_nn
    have hm3 : (d₂ * p_max + gamma₁ * H_sq) * Xsq ≤ c_high * Xsq :=
      mul_le_mul_of_nonneg_right hc3 hXsq_nn
    have hrhs_eq : c_high * (Iw + Iwx + Xsq) = c_high * Iw + c_high * Iwx + c_high * Xsq := by ring
    have hlhs_eq : ((1 / 2 : ℝ) + gamma₁ * l_bar) * Iwx +
        (d₂ * p_max + gamma₁ * H_sq) * Xsq =
        (1 / 2 : ℝ) * Iwx + (gamma₁ * l_bar) * Iwx +
          d₂ * p_max * Xsq + (gamma₁ * H_sq) * Xsq := by ring
    linarith only [hm1, hm2, hm3, hP_up, h0_up, hrhs_eq, hlhs_eq]

/-- Two-sided equivalence between `observerLyapunov` and the target spatial `H¹` plus Euclidean
squared norm along `HasBoundedAxonLength`. -/
theorem observerLyapunov_sandwich (p : AxonParams)
    {P_obs : Matrix (Fin 2) (Fin 2) ℝ} (hP_pos : P_obs.PosDef)
    {d₁ d₂ gamma₁ l_bar : ℝ} (hd₂_pos : 0 < d₂) (hgamma₁_pos : 0 < gamma₁)
    {l : ℝ → ℝ} {w_tilde : ℝ → ℝ → ℝ} {X_tilde : ℝ → Fin 2 → ℝ}
    (hl_len : HasBoundedAxonLength l l_bar)
    (hw_reg : IsMovingDomainReg w_tilde l)
    (hbcL_w : ∀ s ≥ 0, w_tilde (l s) s = dotProduct (plantH p) (X_tilde s)) :
    let p_min := hP_pos.isHermitian.minEigenvalue
    let p_max := hP_pos.isHermitian.maxEigenvalue
    let H_sq := ∑ i : Fin 2, plantH p i ^ 2
    let c_low := min ((1 / 2 : ℝ) * d₁) (min (1 / 2 : ℝ) (d₂ * p_min))
    let c_high := max ((1 / 2 : ℝ) * d₁)
      (max ((1 / 2 : ℝ) + gamma₁ * l_bar) (d₂ * p_max + gamma₁ * H_sq))
    ∀ s ≥ 0,
      c_low * (spatialH1NormSq (fun x ↦ w_tilde x s) (l s) + ∑ i : Fin 2, X_tilde s i ^ 2) ≤
        observerLyapunov P_obs d₁ d₂ gamma₁ l w_tilde X_tilde s ∧
      observerLyapunov P_obs d₁ d₂ gamma₁ l w_tilde X_tilde s ≤
        c_high * (spatialH1NormSq (fun x ↦ w_tilde x s) (l s) + ∑ i : Fin 2, X_tilde s i ^ 2) :=
  fun s hs ↦ observerLyapunov_sandwich_at p hP_pos hd₂_pos hgamma₁_pos hw_reg hbcL_w hs
    (hl_len.2 s hs).1.le (hl_len.2 s hs).2

/-- Spatial `H¹` plus Euclidean observer estimation error measure
`\tilde{\Phi}(t) = \|u(\cdot, t) - \hat{u}(\cdot, t)\|_{H^1(0, l(t))} + |X(t) - \hat{X}(t)|`. -/
noncomputable def observerErrorMeasure (l : ℝ → ℝ) (u_tilde : ℝ → ℝ → ℝ)
    (X_tilde : ℝ → Fin 2 → ℝ) (t : ℝ) : ℝ :=
  spatialH1Norm (fun x ↦ u_tilde x t) (l t) + Real.sqrt (∑ i : Fin 2, X_tilde t i ^ 2)

theorem observerErrorMeasure_def (l : ℝ → ℝ) (u_tilde : ℝ → ℝ → ℝ)
    (X_tilde : ℝ → Fin 2 → ℝ) (t : ℝ) :
    observerErrorMeasure l u_tilde X_tilde t =
      spatialH1Norm (fun x ↦ u_tilde x t) (l t) + Real.sqrt (∑ i : Fin 2, X_tilde t i ^ 2) := by
  unfold observerErrorMeasure; rfl

theorem observerErrorMeasure_nonneg (l : ℝ → ℝ) (u_tilde : ℝ → ℝ → ℝ)
    (X_tilde : ℝ → Fin 2 → ℝ) (t : ℝ) :
    0 ≤ observerErrorMeasure l u_tilde X_tilde t := by
  rw [observerErrorMeasure_def]
  exact add_nonneg (spatialH1Norm_nonneg _ _) (Real.sqrt_nonneg _)

/-- **Theorem 1**: global exponential stability of the observer estimation
error `(u - \hat{u}, X - \hat{X})` in the spatial `H¹` plus Euclidean norm `\tilde{\Phi}(t)`. -/
theorem observer_exponential_stability (p : AxonParams) {l l' : ℝ → ℝ}
    {l_bar v_bar lam gamma₁ l₁ l₂ : ℝ}
    (hl_len : HasBoundedAxonLength l l_bar)
    (hl_spd : HasBoundedGrowthSpeed l l' v_bar)
    (hl'_cont : ContinuousOn l' (Set.Ici 0))
    (hv_bar : v_bar ≤ min (p.D / (8 * l_bar)) ((p.g + lam) / (2 * gamma₁)))
    (hlam : 0 < lam) (hgamma₁ : p.a / p.D ≤ gamma₁)
    (hobs_hurwitz : (observerErrorMat p l₁ l₂).IsHurwitzStable) :
    ∃ M κ : ℝ, 0 < M ∧ 0 < κ ∧
      ∀ {u u_hat : ℝ → ℝ → ℝ} {X X_hat : ℝ → Fin 2 → ℝ} {U : ℝ → ℝ},
        IsLinearizedPlantSol p u X l U →
        IsObserverSol p u_hat X_hat l U (fun x y ↦ -observerGainP1 p lam gamma₁ x y) l₁ l₂
          (fun t ↦ spaceDeriv u (l t) t) (fun t ↦ dotProduct measC (X t)) →
        ∀ t ≥ 0,
          observerErrorMeasure l (fun x s ↦ u x s - u_hat x s) (fun s ↦ X s - X_hat s) t ≤
            M * observerErrorMeasure l (fun x s ↦ u x s - u_hat x s) (fun s ↦ X s - X_hat s) 0 *
              Real.exp (-κ * t) := by
  obtain ⟨P_obs, hP_symm, hP_pos, hlyap⟩ :=
    exists_posDef_lyapunov_finTwo hobs_hurwitz posDef_one_finTwo
  obtain ⟨d₁, d₂, α₁, hd₁_pos, hd₂_pos, hα₁_pos, hlyap_decay⟩ :=
    observer_lyapunov_decay p hl_len hl_spd hl'_cont hv_bar hlam hgamma₁ hP_symm hP_pos
      posDef_one_finTwo hlyap
  obtain ⟨C_fwd, C_inv, _, _, hequiv⟩ :=
    observer_spatialH1NormSq_equiv p lam gamma₁ l_bar
  set C₁ : ℝ := max 1 C_fwd
  set C₂ : ℝ := max 1 C_inv
  have hC₁_ge : 1 ≤ C₁ := le_max_left _ _
  have hC₂_ge : 1 ≤ C₂ := le_max_left _ _
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one hC₁_ge
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le zero_lt_one hC₂_ge
  have hl_bar : 0 < l_bar := hl_len.1
  have hgamma₁_pos : 0 < gamma₁ := lt_of_lt_of_le (div_pos p.ha p.hD) hgamma₁
  let p_min : ℝ := hP_pos.isHermitian.minEigenvalue
  let p_max : ℝ := hP_pos.isHermitian.maxEigenvalue
  have hp_min : 0 < p_min := hP_pos.minEigenvalue_pos
  have hp_max : 0 < p_max := hp_min.trans_le hP_pos.isHermitian.minEigenvalue_le_maxEigenvalue
  let H_sq : ℝ := ∑ i : Fin 2, plantH p i ^ 2
  have hH_sq_nn : 0 ≤ H_sq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let c_low : ℝ := min ((1 / 2 : ℝ) * d₁) (min (1 / 2 : ℝ) (d₂ * p_min))
  have hc_low_pos : 0 < c_low := by
    dsimp [c_low]
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let c_high : ℝ := max ((1 / 2 : ℝ) * d₁)
    (max ((1 / 2 : ℝ) + gamma₁ * l_bar) (d₂ * p_max + gamma₁ * H_sq))
  have hc_high_pos : 0 < c_high := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let C_tot : ℝ := 2 * (c_high / c_low) * C₁ * C₂
  have hC_tot_pos : 0 < C_tot := by dsimp [C_tot]; positivity
  refine ⟨Real.sqrt C_tot, α₁ / 2, Real.sqrt_pos.mpr hC_tot_pos, half_pos hα₁_pos, ?_⟩
  intro u u_hat X X_hat U hu hu_hat t ht
  let u_tilde : ℝ → ℝ → ℝ := fun x s ↦ u x s - u_hat x s
  let X_tilde : ℝ → Fin 2 → ℝ := fun s ↦ X s - X_hat s
  have herr : IsObserverErrorSol p u_tilde X_tilde l
      (fun x y ↦ -observerGainP1 p lam gamma₁ x y) l₁ l₂ :=
    isObserverErrorSol_sub hu hu_hat (fun s hs ↦ (hl_len.2 s hs).1.le)
  have herr' : IsObserverErrorSol p u_tilde X_tilde l
      (fun x y ↦ -(p.D * observerKernelP p lam gamma₁ (x, y))) l₁ l₂ := by
    simpa only [observerGainP1_apply] using herr
  have htar : IsObserverTargetSol p (observerBkstFwd p lam gamma₁ l u_tilde) X_tilde l l'
      (fun x y ↦ observerKernelQ p lam gamma₁ (x, y)) l₁ l₂ lam gamma₁ :=
    isObserverTargetSol_of_isObserverErrorSol p herr' hl_spd.2.1 hl'_cont
      (fun s hs ↦ (hl_len.2 s hs).1.le)
  let w_tilde := observerBkstFwd p lam gamma₁ l u_tilde
  let V : ℝ → ℝ := observerLyapunov P_obs d₁ d₂ gamma₁ l w_tilde X_tilde
  obtain ⟨V', hVd⟩ := hlyap_decay htar
  have hV_cont : ContinuousOn V (Set.Ici 0) := fun s hs ↦ (hVd s hs).1.continuousWithinAt
  have hV_decay : V t ≤ V 0 * Real.exp (-α₁ * t) := by
    have h0 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont
      (fun s hs ↦ ((hVd s hs).1).mono (Ici_subset_Ici.mpr hs))
      (fun s hs ↦ (hVd s hs).2) ht
    simpa only [sub_zero] using h0
  rcases htar with ⟨hw_reg, _, _, hbcL_w, _⟩
  rcases herr with ⟨⟨U_u, hU_u, hlU_u, hu1, _⟩, _, _, _, _⟩
  have hV_sand := observerLyapunov_sandwich p hP_pos (d₁ := d₁) hd₂_pos hgamma₁_pos hl_len
    hw_reg hbcL_w
  have hu_cd : ∀ s ≥ 0, ContDiffOn ℝ 1 (fun x ↦ u_tilde x s) (Icc 0 (l s)) := fun s hs ↦
    hu1.comp (contDiffOn_id.prodMk contDiffOn_const) fun x hx ↦
      ⟨hlU_u ⟨hs, hx.1, hx.2⟩, trivial, hs⟩
  have heq_t := hequiv (hl_len.2 t ht).1.le (hl_len.2 t ht).2 (hu_cd t ht)
  have heq_0 := hequiv (hl_len.2 0 le_rfl).1.le (hl_len.2 0 le_rfl).2 (hu_cd 0 le_rfl)
  set Ψu_t := spatialH1NormSq (fun x ↦ u_tilde x t) (l t) + ∑ i : Fin 2, X_tilde t i ^ 2
  set Ψu_0 := spatialH1NormSq (fun x ↦ u_tilde x 0) (l 0) + ∑ i : Fin 2, X_tilde 0 i ^ 2
  set Ψw_t := spatialH1NormSq (fun x ↦ w_tilde x t) (l t) + ∑ i : Fin 2, X_tilde t i ^ 2
  set Ψw_0 := spatialH1NormSq (fun x ↦ w_tilde x 0) (l 0) + ∑ i : Fin 2, X_tilde 0 i ^ 2
  have hΨu_decay : Ψu_t ≤ (C_tot / 2) * Ψu_0 * Real.exp (-α₁ * t) := by
    have h1 : Ψu_t ≤ C₂ * Ψw_t := by
      dsimp only [Ψu_t, Ψw_t, w_tilde]
      have hX_nn : 0 ≤ ∑ i : Fin 2, X_tilde t i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hsp_nn : 0 ≤
          spatialH1NormSq (fun x ↦ observerBkstFwd p lam gamma₁ l u_tilde x t) (l t) :=
        spatialH1NormSq_nonneg (hl_len.2 t ht).1.le
      have hC_inv_le : C_inv ≤ C₂ := le_max_right _ _
      nlinarith only [heq_t.2, hC_inv_le, hC₂_ge, hX_nn, hsp_nn]
    have h2 : c_low * Ψw_t ≤ V t := (hV_sand t ht).1
    have h3 : V 0 ≤ c_high * Ψw_0 := (hV_sand 0 le_rfl).2
    have h4 : Ψw_0 ≤ C₁ * Ψu_0 := by
      dsimp only [Ψw_0, Ψu_0, w_tilde]
      have hX_nn : 0 ≤ ∑ i : Fin 2, X_tilde 0 i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hsp_nn : 0 ≤ spatialH1NormSq (fun x ↦ u_tilde x 0) (l 0) :=
        spatialH1NormSq_nonneg (hl_len.2 0 le_rfl).1.le
      have hC_fwd_le : C_fwd ≤ C₁ := le_max_right _ _
      nlinarith only [heq_0.1, hC_fwd_le, hC₁_ge, hX_nn, hsp_nn]
    have hVw : Ψw_t ≤ (c_high / c_low) * Ψw_0 * Real.exp (-α₁ * t) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc_low_pos]
      have hmul1 : Ψw_t * c_low ≤ V t := (mul_comm _ _).trans_le h2
      have hmul2 : V t ≤ V 0 * Real.exp (-α₁ * t) := hV_decay
      have hmul3 : V 0 * Real.exp (-α₁ * t) ≤ c_high * Ψw_0 * Real.exp (-α₁ * t) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)
      exact hmul1.trans (hmul2.trans hmul3)
    have htot_eq : C₂ * ((c_high / c_low) * (C₁ * Ψu_0) * Real.exp (-α₁ * t)) =
        (C_tot / 2) * Ψu_0 * Real.exp (-α₁ * t) := by
      dsimp only [C_tot]; ring
    calc Ψu_t ≤ C₂ * Ψw_t := h1
      _ ≤ C₂ * ((c_high / c_low) * Ψw_0 * Real.exp (-α₁ * t)) :=
          mul_le_mul_of_nonneg_left hVw hC₂_pos.le
      _ ≤ C₂ * ((c_high / c_low) * (C₁ * Ψu_0) * Real.exp (-α₁ * t)) := by
          gcongr
      _ = (C_tot / 2) * Ψu_0 * Real.exp (-α₁ * t) := htot_eq
  have hΦ_t_sq : observerErrorMeasure l u_tilde X_tilde t ^ 2 ≤ 2 * Ψu_t := by
    rw [observerErrorMeasure_def, spatialH1Norm_def]
    have ha := spatialH1NormSq_nonneg (hl_len.2 t ht).1.le (f := fun x ↦ u_tilde x t)
    have hb : 0 ≤ ∑ i : Fin 2, X_tilde t i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsqa : Real.sqrt (spatialH1NormSq (fun x ↦ u_tilde x t) (l t)) ^ 2 =
        spatialH1NormSq (fun x ↦ u_tilde x t) (l t) := Real.sq_sqrt ha
    have hsqb : Real.sqrt (∑ i : Fin 2, X_tilde t i ^ 2) ^ 2 =
        ∑ i : Fin 2, X_tilde t i ^ 2 := Real.sq_sqrt hb
    have hdiff := sq_nonneg (Real.sqrt (spatialH1NormSq (fun x ↦ u_tilde x t) (l t)) -
      Real.sqrt (∑ i : Fin 2, X_tilde t i ^ 2))
    dsimp only [Ψu_t]
    nlinarith only [hsqa, hsqb, hdiff]
  have hΦ_0_sq : Ψu_0 ≤ observerErrorMeasure l u_tilde X_tilde 0 ^ 2 := by
    rw [observerErrorMeasure_def, spatialH1Norm_def]
    have ha := spatialH1NormSq_nonneg (hl_len.2 0 le_rfl).1.le (f := fun x ↦ u_tilde x 0)
    have hb : 0 ≤ ∑ i : Fin 2, X_tilde 0 i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsqa : Real.sqrt (spatialH1NormSq (fun x ↦ u_tilde x 0) (l 0)) ^ 2 =
        spatialH1NormSq (fun x ↦ u_tilde x 0) (l 0) := Real.sq_sqrt ha
    have hsqb : Real.sqrt (∑ i : Fin 2, X_tilde 0 i ^ 2) ^ 2 =
        ∑ i : Fin 2, X_tilde 0 i ^ 2 := Real.sq_sqrt hb
    have hnn1 : 0 ≤ Real.sqrt (spatialH1NormSq (fun x ↦ u_tilde x 0) (l 0)) := Real.sqrt_nonneg _
    have hnn2 : 0 ≤ Real.sqrt (∑ i : Fin 2, X_tilde 0 i ^ 2) := Real.sqrt_nonneg _
    dsimp only [Ψu_0]
    nlinarith only [hsqa, hsqb, hnn1, hnn2]
  refine le_of_sq_le_sq ?_
    (mul_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (observerErrorMeasure_nonneg l _ _ 0))
      (Real.exp_nonneg _))
  have hsq_exp : Real.exp (-(α₁ / 2) * t) ^ 2 = Real.exp (-α₁ * t) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  calc observerErrorMeasure l u_tilde X_tilde t ^ 2
      ≤ 2 * Ψu_t := hΦ_t_sq
    _ ≤ 2 * ((C_tot / 2) * Ψu_0 * Real.exp (-α₁ * t)) :=
        mul_le_mul_of_nonneg_left hΨu_decay (by norm_num)
    _ = C_tot * Ψu_0 * Real.exp (-α₁ * t) := by ring
    _ ≤ C_tot * observerErrorMeasure l u_tilde X_tilde 0 ^ 2 * Real.exp (-α₁ * t) := by gcongr
    _ = (Real.sqrt C_tot * observerErrorMeasure l u_tilde X_tilde 0 *
          Real.exp (-(α₁ / 2) * t)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hC_tot_pos.le, hsq_exp]

/-- Joint non-vacuity witness for `observer_exponential_stability` on `biologicalParams` with
`lam = 0.05`, `gamma₁ = D / a`, constant axon length `l(t) = l_s`, and a genuinely non-zero
plant, observer, and estimation-error trajectory (`u (l_s, 0) ≠ 0`, `X(0) ≠ 0`, and
`0 < observerErrorMeasure l (u - u_hat) (X - X_hat) 0`). -/
theorem exists_observer_stability_witness :
    ∃ (l_bar v_bar lam gamma₁ l₁ l₂ : ℝ) (l l' : ℝ → ℝ)
      (u u_hat : ℝ → ℝ → ℝ) (X X_hat : ℝ → Fin 2 → ℝ) (U : ℝ → ℝ),
      HasBoundedAxonLength l l_bar ∧
      HasBoundedGrowthSpeed l l' v_bar ∧
      ContinuousOn l' (Set.Ici 0) ∧
      v_bar ≤ min (biologicalParams.D / (8 * l_bar))
        ((biologicalParams.g + lam) / (2 * gamma₁)) ∧
      0 < lam ∧
      biologicalParams.a / biologicalParams.D ≤ gamma₁ ∧
      (observerErrorMat biologicalParams l₁ l₂).IsHurwitzStable ∧
      IsLinearizedPlantSol biologicalParams u X l U ∧
      IsObserverSol biologicalParams u_hat X_hat l U
        (fun x y ↦ -observerGainP1 biologicalParams lam gamma₁ x y) l₁ l₂
        (fun t ↦ spaceDeriv u (l t) t)
        (fun t ↦ dotProduct measC (X t)) ∧
      u biologicalParams.l_s 0 ≠ 0 ∧
      X 0 1 ≠ 0 ∧
      0 < observerErrorMeasure l (fun x s ↦ u x s - u_hat x s) (fun s ↦ X s - X_hat s) 0 := by
  let p := biologicalParams
  have hD_eq : p.D = (10 : ℝ) * 10 ^ (-6 : ℤ) := rfl
  have ha_eq : p.a = (1 : ℝ) * 10 ^ (-8 : ℤ) := rfl
  have hg_eq : p.g = (5 : ℝ) * 10 ^ (-7 : ℤ) := rfl
  have hlc_eq : p.l_c = (4 : ℝ) * 10 ^ (-6 : ℤ) := rfl
  have hls_eq : p.l_s = (12 : ℝ) * 10 ^ (-6 : ℤ) := rfl
  have hcinf_eq : p.c_inf = 0.0119 := rfl
  have hat_eq : p.a_tilde =
      ((1 : ℝ) * 10 ^ (-8 : ℤ) - (5 : ℝ) * 10 ^ (-7 : ℤ) * ((4 : ℝ) * 10 ^ (-6 : ℤ)) -
        (1.783 : ℝ) * 10 ^ (-5 : ℤ) * 0.0119 - 0.053 * ((4 : ℝ) * 10 ^ (-6 : ℤ))) /
      ((4 : ℝ) * 10 ^ (-6 : ℤ)) := rfl
  have hat_neg : p.a_tilde < 0 := by rw [hat_eq]; norm_num
  obtain ⟨u₀, X₀, hu₀_sol, hu₀_L, hX₀_1, hu₀_tip⟩ := stationary_linearizedPlantSol_witness p
  obtain ⟨l₁, l₂, u_tilde, X_tilde, hobs_hurwitz, hut_reg, hut_pde, hut_bc0, hut_bcL,
    hut_bcR, hXt_ode, hXt_0⟩ := decaying_observerError_mode p hat_neg
  let l : ℝ → ℝ := fun _ ↦ p.l_s
  let l' : ℝ → ℝ := fun _ ↦ 0
  let u_hat : ℝ → ℝ → ℝ := fun x t ↦ u₀ x t - u_tilde x t
  let X_hat : ℝ → Fin 2 → ℝ := fun t ↦ X₀ t - X_tilde t
  let U : ℝ → ℝ := fun t ↦ spaceDeriv u₀ 0 t
  have hreg_u₀ := hu₀_sol.1
  have hsd_uh : ∀ x t, (x, t) ∈ movingDomain l →
      spaceDeriv u_hat x t = spaceDeriv u₀ x t - spaceDeriv u_tilde x t := by
    intro x t hp
    rcases hreg_u₀ with ⟨U₁, hU₁, hl₁, hu1, _⟩
    rcases hut_reg with ⟨U₂, hU₂, hl₂, hu2, _⟩
    have h1 := hasDerivAt_spaceDeriv hU₁ hu1 ⟨hl₁ hp, movingDomain_subset_halfPlanePos l hp⟩
    have h2 := hasDerivAt_spaceDeriv hU₂ hu2 ⟨hl₂ hp, movingDomain_subset_halfPlanePos l hp⟩
    exact (h1.sub h2).deriv
  have hsd2_uh : ∀ x t, (x, t) ∈ movingDomain l →
      spaceDeriv2 u_hat x t = spaceDeriv2 u₀ x t - spaceDeriv2 u_tilde x t := by
    intro x t hp
    rcases hreg_u₀ with ⟨U₁, hU₁, hl₁, hu1, hux1⟩
    rcases hut_reg with ⟨U₂, hU₂, hl₂, hu2, hux2⟩
    have hp1 : (x, t) ∈ U₁ ∩ halfPlanePos := ⟨hl₁ hp, movingDomain_subset_halfPlanePos l hp⟩
    have hp2 : (x, t) ∈ U₂ ∩ halfPlanePos := ⟨hl₂ hp, movingDomain_subset_halfPlanePos l hp⟩
    have h1 := hasDerivAt_spaceDeriv2 hU₁ hux1 hp1
    have h2 := hasDerivAt_spaceDeriv2 hU₂ hux2 hp2
    have hnhd1 : {y : ℝ | (y, t) ∈ U₁} ∈ 𝓝 x :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hU₁.mem_nhds hp1.1)
    have hnhd2 : {y : ℝ | (y, t) ∈ U₂} ∈ 𝓝 x :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hU₂.mem_nhds hp2.1)
    have hev : (fun y ↦ spaceDeriv u_hat y t) =ᶠ[𝓝 x]
        fun y ↦ spaceDeriv u₀ y t - spaceDeriv u_tilde y t := by
      filter_upwards [hnhd1, hnhd2] with y hy1 hy2
      exact ((hasDerivAt_spaceDeriv hU₁ hu1 ⟨hy1, trivial, hp.1⟩).sub
        (hasDerivAt_spaceDeriv hU₂ hu2 ⟨hy2, trivial, hp.1⟩)).deriv
    exact ((h1.sub h2).congr_of_eventuallyEq hev).deriv
  have htd_uh : ∀ x t, (x, t) ∈ movingDomain l →
      timeDeriv u_hat x t = timeDeriv u₀ x t - timeDeriv u_tilde x t := by
    intro x t hp
    rcases hreg_u₀ with ⟨U₁, hU₁, hl₁, hu1, _⟩
    rcases hut_reg with ⟨U₂, hU₂, hl₂, hu2, _⟩
    have h1 := hasDerivWithinAt_timeDeriv hU₁ hu1 ⟨hl₁ hp, movingDomain_subset_halfPlanePos l hp⟩
    have h2 := hasDerivWithinAt_timeDeriv hU₂ hu2 ⟨hl₂ hp, movingDomain_subset_halfPlanePos l hp⟩
    exact (h1.sub h2).derivWithin (uniqueDiffOn_Ici 0 t hp.1)
  refine ⟨p.l_s, (1 : ℝ) * 10 ^ (-6 : ℤ), 0.05, p.D / p.a, l₁, l₂, l, l', u₀, u_hat, X₀, X_hat, U,
    ⟨p.hl_s, fun _ _ ↦ ⟨p.hl_s, le_rfl⟩⟩,
    ⟨by norm_num, fun _ _ ↦ hasDerivWithinAt_const _ (Set.Ici 0) p.l_s,
      fun _ _ ↦ by rw [abs_zero]; norm_num⟩,
    continuousOn_const, ?_, by norm_num, ?_, hobs_hurwitz, hu₀_sol, ?_, ?_, ?_, ?_⟩
  · rw [hD_eq, ha_eq, hg_eq, hls_eq]; norm_num
  · rw [hD_eq, ha_eq]; norm_num
  · refine ⟨isMovingDomainReg_sub hreg_u₀ hut_reg, ?_, ?_, ?_, ?_⟩
    · intro p₀ hp₀
      have hpL : (l p₀.2, p₀.2) ∈ movingDomain l := ⟨hp₀.1, p.hl_s.le, le_rfl⟩
      have hinj : spaceDeriv u₀ (l p₀.2) p₀.2 - spaceDeriv u_hat (l p₀.2) p₀.2 = 0 := by
        rw [hsd_uh (l p₀.2) p₀.2 hpL]
        dsimp only [l]
        rw [hu₀_tip p₀.2, hut_bcL p₀.2, sub_self, sub_self]
      rw [htd_uh p₀.1 p₀.2 hp₀, hsd_uh p₀.1 p₀.2 hp₀, hsd2_uh p₀.1 p₀.2 hp₀,
        hu₀_sol.2.1 p₀ hp₀, hut_pde p₀ hp₀, hinj, mul_zero, add_zero]
      dsimp only [u_hat]
      ring
    · intro t ht
      rw [hsd_uh 0 t ⟨ht, le_rfl, p.hl_s.le⟩, hut_bc0 t, sub_zero]
    · intro t ht
      dsimp only [u_hat, X_hat, l]
      rw [hu₀_sol.2.2.2.1 t ht, hut_bcR t]
      simp [p, dotProduct, mul_sub]
    · intro t ht
      have hode := (hu₀_sol.2.2.2.2 t ht).sub (hXt_ode t ht)
      have heq : plantA p *ᵥ X₀ t + spaceDeriv u₀ (l t) t • plantB p -
          observerErrorMat p l₁ l₂ *ᵥ X_tilde t =
          plantA p *ᵥ X_hat t + spaceDeriv u₀ (l t) t • plantB p +
            (dotProduct measC (X₀ t) - dotProduct measC (X_hat t)) • observerGainVec l₁ l₂ := by
        ext i
        rw [observerErrorMat_def]
        fin_cases i <;>
          simp [X_hat, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct] <;>
          ring
      exact hode.congr_deriv heq
  · rw [hu₀_L, plantH_apply, hD_eq, ha_eq, hg_eq, hlc_eq, hcinf_eq]
    norm_num
  · rw [hX₀_1]; norm_num
  · rw [observerErrorMeasure_def]
    have hsp : 0 ≤ spatialH1Norm (fun x ↦ u₀ x 0 - u_hat x 0) (l 0) :=
      spatialH1Norm_nonneg _ _
    have hX : 0 < Real.sqrt (∑ i : Fin 2, (X₀ 0 - X_hat 0) i ^ 2) := by
      rw [Real.sqrt_pos, Fin.sum_univ_two]
      have h0 : (X₀ 0 - X_hat 0) 0 = 1 := by simp [X_hat, hXt_0]
      rw [h0]
      positivity
    linarith

end ObserverExponentialStability

end Papers.arxiv_2203_16733

end
