module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Abdul Halim, Mohammad El Smaily,
   "Asymptotic regimes of an integro-difference equation with discontinuous kernel",
   arXiv:2207.12277 (v1), https://arxiv.org/abs/2207.12277. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12277.Properties
public import Papers.arxiv_2207_12277.Spectrum

import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Convergence Regimes and Extinction Threshold (`arXiv:2207.12277v1`)

This module formalizes Theorems 1–3 and Corollary 1 of Omar Abdul Halim and Mohammad El Smaily,
*Asymptotic regimes of an integro-difference equation with discontinuous kernel*
(`arXiv:2207.12277v1`, `paper-Final.tex`, lines 139–180 and
321–455), governing the long-time convergence and extinction threshold of
$u_{n+1} = \mathcal{T}(u_n)$ in $L^2((-a, a))$.

## Main declarations

- **Theorem 1 (extinction for $\lambda_0 \le 1$, $F(0) = 0$)**:
  `Papers.arxiv_2207_12277.convergence_to_equil`.
- **Mortality spectral-radius bound and Corollary 1 ($r_0 \le 1$)**:
  `Papers.arxiv_2207_12277.gelfandRadius_ideLinearOp_le_of_integral_le_one`,
  `Papers.arxiv_2207_12277.gelfandRadius_ideLinearOp_le_one`,
  `Papers.arxiv_2207_12277.r0_theorem`.
- **Theorem 2 (persistence and convergence for $\lambda_0 > 1$, $F(0) = 0$)**:
  `Papers.arxiv_2207_12277.nonzero_equilibrium`.
- **Theorem 3 (unconditional persistence for $F(0) > 0$)**:
  `Papers.arxiv_2207_12277.case_F_zero_pos`.

## Source correspondence

- : `Papers.arxiv_2207_12277.convergence_to_equil`.
- :
  `Papers.arxiv_2207_12277.gelfandRadius_ideLinearOp_le_of_integral_le_one`,
  `Papers.arxiv_2207_12277.gelfandRadius_ideLinearOp_le_one`.
- : `Papers.arxiv_2207_12277.r0_theorem`.
- : `Papers.arxiv_2207_12277.nonzero_equilibrium`.
- : `Papers.arxiv_2207_12277.case_F_zero_pos`.

## Formalization Notes

- **Erratum 3**: Corollary 1 assumes both hypothesis (H3)
  (`IsGrowthNonlinearity`, which asserts `r₀ > 1`) and `r₀ ≤ 1`, which are jointly inconsistent.
  `r0_theorem` retains `IsSublinearGrowth F r₀` together with `r₀ ≤ 1` and sub-unit mortality
  `∀ x ∈ Set.Ioo (-a) a, ∫ y, k x y ∂(omegaMeasure a) ≤ 1`.
- **Erratum 4**: assuming global continuity of $F$ in (H2) is
  incompatible with $F = 0$ on $(-\infty, 0)$ and $F(0) > 0$; `case_F_zero_pos` uses
  `IsBoundedRightContinuousNonneg F M`.
- **Theorem 2 initial nonzero condition**: since $u_0 \in X
  \subseteq L^2(\Omega)$ is only constrained up to null sets by $\mathcal{T}(u_0)$, `u₀ ≢ 0`
  cannot be pointwise (`∃ x ∈ (-a, a), u₀ x ≠ 0`, which allows null-supported spikes giving
  `u₁ ≡ 0`), and is formalized as `¬ u₀ =ᵐ[omegaMeasure a] 0`. In `case_F_zero_pos` ($F(0) > 0$),
  both `u₀ ≥ 0` and `u₀ ≢ 0` are unused and omitted (strictly generalizing the theorem).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_12277

open Filter MeasureTheory Set
open scoped Topology Papers.arxiv_2207_12277

section Helpers

private theorem zero_mem_Ioo_of_pos {a : ℝ} (ha : 0 < a) : (0 : ℝ) ∈ Set.Ioo (-a) a :=
  ⟨neg_lt_zero.mpr ha, ha⟩

private theorem upperBound_pos_of_kernel {a δ Λ M : ℝ} {k : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hk : IsPiecewiseContinuousKernel a δ Λ k)
    (hFb : ∀ y, 0 ≤ F y ∧ F y ≤ M) : 0 < Λ ∧ 0 ≤ M := by
  have h0 := zero_mem_Ioo_of_pos ha
  obtain ⟨hlo, hhi⟩ := hk.1 0 h0 0 h0
  exact ⟨hδ.trans (hlo.trans_le hhi), (hFb 0).1.trans (hFb 0).2⟩

private theorem abs_kernel_le_max_bounds {a δ Λ : ℝ} {k : ℝ → ℝ → ℝ}
    (hk : IsPiecewiseContinuousKernel a δ Λ k) {x y : ℝ}
    (hx : x ∈ Set.Ioo (-a) a) (hy : y ∈ Set.Ioo (-a) a) :
    |k x y| ≤ max |δ| |Λ| := by
  obtain ⟨hlo, hhi⟩ := hk.1 x hx y hy
  exact abs_le.mpr
    ⟨by linarith [neg_abs_le δ, le_max_left |δ| |Λ|],
     by linarith [le_abs_self Λ, le_max_right |δ| |Λ|]⟩

private theorem integrable_kernel_mul_bound {a δ Λ : ℝ} {k : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Set.Ioo (-a) a) (hk : IsPiecewiseContinuousKernel a δ Λ k)
    (hφ_meas : AEStronglyMeasurable φ (omegaMeasure a))
    (hφ_int : Integrable φ (omegaMeasure a)) :
    Integrable (fun y ↦ k x y * φ y) (omegaMeasure a) := by
  refine Integrable.mono' (hφ_int.norm.const_mul (max |δ| |Λ|)) ((hk.2.1 x hx).mul hφ_meas) ?_
  filter_upwards [mem_Ioo_ae_omegaMeasure a] with y hy
  calc ‖k x y * φ y‖ = |k x y| * ‖φ y‖ := by rw [norm_mul, Real.norm_eq_abs]
    _ ≤ max |δ| |Λ| * ‖φ y‖ := mul_le_mul_of_nonneg_right (abs_kernel_le_max_bounds hk hx hy)
        (norm_nonneg _)

private theorem integrable_kernel_slice {a δ Λ : ℝ} {k : ℝ → ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Set.Ioo (-a) a) (hk : IsPiecewiseContinuousKernel a δ Λ k) :
    Integrable (k x) (omegaMeasure a) := by
  refine Integrable.of_bound (hk.2.1 x hx) (max |δ| |Λ|) ?_
  filter_upwards [mem_Ioo_ae_omegaMeasure a] with y hy
  simpa only [Real.norm_eq_abs] using abs_kernel_le_max_bounds hk hx hy

private theorem integrable_F_apply_of_bounded {a M : ℝ} {F u : ℝ → ℝ}
    (hFm : Measurable F) (hFb : ∀ y, 0 ≤ F y ∧ F y ≤ M)
    (hu : AEStronglyMeasurable u (omegaMeasure a)) :
    Integrable (fun y ↦ F (u y)) (omegaMeasure a) := by
  refine Integrable.of_bound (hFm.comp_aemeasurable hu.aemeasurable).aestronglyMeasurable M ?_
  filter_upwards with y
  have hFy := hFb (u y)
  rw [Real.norm_eq_abs, abs_of_nonneg hFy.1]
  exact hFy.2

private theorem integral_F_pos_of_ae_nonneg_ne_zero {a M r₀ : ℝ} {F u₀ : ℝ → ℝ}
    (hFb : ∀ y, 0 ≤ F y ∧ F y ≤ M) (hF₃ : IsSublinearGrowth F r₀)
    (hu₀_meas : AEStronglyMeasurable u₀ (omegaMeasure a))
    (hu₀_nn : ∀ x ∈ Set.Ioo (-a) a, 0 ≤ u₀ x) (hu₀_ne : ¬ u₀ =ᵐ[omegaMeasure a] 0) :
    0 < ∫ y, F (u₀ y) ∂(omegaMeasure a) := by
  have hFm := measurable_of_isSublinearGrowth hF₃
  have hInt := integrable_F_apply_of_bounded hFm hFb hu₀_meas
  refine lt_of_le_of_ne (integral_nonneg fun y ↦ (hFb (u₀ y)).1) fun h0 ↦ hu₀_ne ?_
  have hzero : (fun y ↦ F (u₀ y)) =ᵐ[omegaMeasure a] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun y ↦ (hFb (u₀ y)).1) hInt).mp h0.symm
  filter_upwards [mem_Ioo_ae_omegaMeasure a, hzero] with y hy hFy0
  by_contra huy
  have huy_pos : 0 < u₀ y := lt_of_le_of_ne (hu₀_nn y hy) (Ne.symm huy)
  exact (pos_of_pos_of_isSublinearGrowth hF₃ huy_pos).ne' hFy0

private theorem upper_orbit_converges {a δ Λ M r₀ : ℝ} {k : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hk : IsPiecewiseContinuousKernel a δ Λ k)
    (hFc : ContinuousOn F (Set.Ici 0)) (hFb : ∀ y, 0 ≤ F y ∧ F y ≤ M)
    (hF₃ : IsSublinearGrowth F r₀) :
    ∃ (N : ℝ) (w : ℝ → ℝ),
      2 * a * Λ * M < N ∧ 0 ≤ N ∧
      IsStationarySolution a k F w ∧
      (∀ x ∈ Set.Ioo (-a) a, 0 ≤ w x) ∧
      ∀ x ∈ Set.Ioo (-a) a,
        Tendsto (fun n ↦ (ideOp a k F)^[n] (fun _ ↦ N) x) atTop (𝓝 (w x)) := by
  obtain ⟨hΛ_pos, hM_nn⟩ := upperBound_pos_of_kernel ha hδ hk hFb
  have hFm := measurable_of_isSublinearGrowth hF₃
  have hF_mono := monotone_of_isSublinearGrowth hF₃
  let N : ℝ := 2 * a * Λ * M + 1
  have hN_nn : 0 ≤ N := by dsimp [N]; positivity
  have hN_meas : AEStronglyMeasurable (fun _ : ℝ ↦ N) (omegaMeasure a) :=
    aestronglyMeasurable_const
  have hN_super : ∀ x ∈ Set.Ioo (-a) a, ideOp a k F (fun _ ↦ N) x ≤ N := fun x hx ↦
    (ideOp_le_bound ha.le hx hΛ_pos.le hk hFb).trans (by dsimp [N]; linarith)
  have h_anti := antitone_ideOp_iterate ha hδ.le hk hFm hFb hF_mono hN_meas hN_super
  have h_nn : ∀ n : ℕ, ∀ x ∈ Set.Ioo (-a) a, 0 ≤ (ideOp a k F)^[n] (fun _ ↦ N) x
    | 0, _, _ => hN_nn
    | n + 1, x, hx => by
        rw [Function.iterate_succ_apply']
        exact ideOp_nonneg hx hδ.le hk fun y ↦ (hFb y).1
  let w : ℝ → ℝ := fun x ↦ ⨅ n : ℕ, (ideOp a k F)^[n] (fun _ ↦ N) x
  have hlim : ∀ x ∈ Set.Ioo (-a) a,
      Tendsto (fun n ↦ (ideOp a k F)^[n] (fun _ ↦ N) x) atTop (𝓝 (w x)) := fun x hx ↦ by
    have hbdd : BddBelow (Set.range fun n ↦ (ideOp a k F)^[n] (fun _ ↦ N) x) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; exact h_nn n x hx⟩
    exact tendsto_atTop_ciInf (fun m n hmn ↦ h_anti hmn x hx) hbdd
  have hw_nn : ∀ x ∈ Set.Ioo (-a) a, 0 ≤ w x := fun x hx ↦
    ge_of_tendsto (hlim x hx) (Eventually.of_forall fun n ↦ h_nn n x hx)
  have hw_stat := isStationarySolution_of_tendsto_ideOp_iterate
    ha hδ.le hk hFc hFm hFb hN_meas hlim
  exact ⟨N, w, by dsimp [N]; linarith, hN_nn, hw_stat, hw_nn, hlim⟩

private theorem convergence_to_equil_core {a δ Λ M r₀ : ℝ} {k : ℝ → ℝ → ℝ} {F w : ℝ → ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hk : IsPiecewiseContinuousKernel a δ Λ k)
    (hFb : ∀ y, 0 ≤ F y ∧ F y ≤ M) (hF₃ : IsSublinearGrowth F r₀) (hF0 : F 0 = 0)
    (hlam : gelfandRadius (ideLinearOp a r₀ δ Λ k ha hk) ≤ 1)
    (hw : IsStationarySolution a k F w) :
    Set.EqOn w 0 (Set.Ioo (-a) a) := by
  intro z hz
  rw [Pi.zero_apply]
  by_contra hwz
  obtain ⟨cw, hcw_pos, hcw_le⟩ :=
    exists_pos_le_of_isStationarySolution_of_ne_zero ha hδ hk hFb hF₃ hw ⟨z, hz, hwz⟩
  have hr₀_pos : 0 < r₀ := deriv_pos_of_isSublinearGrowth hF₃ hF0
  obtain ⟨φ, cφ, _, hcφ_pos, _, hφ_memLp, hφ_bounds, hφ_eig⟩ :=
    exists_pos_bounded_eigenfunction_ideLinearOp ha hδ hr₀_pos hk
  let lam : ℝ := gelfandRadius (ideLinearOp a r₀ δ Λ k ha hk)
  let θ : ℝ := F cw / (r₀ * cw)
  have hFcw_pos : 0 < F cw := pos_of_pos_of_isSublinearGrowth hF₃ hcw_pos
  have hFcw_lt : F cw < r₀ * cw := apply_lt_mul_of_isSublinearGrowth hF₃ hF0 hcw_pos
  have hθ_pos : 0 < θ := div_pos hFcw_pos (mul_pos hr₀_pos hcw_pos)
  have hθ_lt : θ < 1 := (div_lt_one (mul_pos hr₀_pos hcw_pos)).mpr hFcw_lt
  have hF_le_θ : ∀ y ∈ Set.Ioo (-a) a, F (w y) ≤ θ * (r₀ * w y) := fun y hy ↦ by
    rcases eq_or_lt_of_le (hcw_le y hy) with heq | hlt
    · rw [← heq]
      dsimp [θ]
      rw [div_mul_cancel₀ _ (mul_pos hr₀_pos hcw_pos).ne']
    · have hwy_pos : 0 < w y := hcw_pos.trans hlt
      have hdiv := hF₃.2.2.2 hcw_pos hlt
      have hmul : F (w y) < (F cw / cw) * w y := (div_lt_iff₀ hwy_pos).mp hdiv
      have hθ_eq : θ * (r₀ * w y) = (F cw / cw) * w y := by
        dsimp [θ]
        field_simp [hr₀_pos.ne', hcw_pos.ne']
      exact hmul.le.trans_eq hθ_eq.symm
  obtain ⟨hΛ_pos, hM_nn⟩ := upperBound_pos_of_kernel ha hδ hk hFb
  let Kw : ℝ := (2 * a * Λ * M + 1) / cφ
  have hKw_pos : 0 < Kw := by dsimp [Kw]; positivity
  have h_base : ∀ x ∈ Set.Ioo (-a) a, w x ≤ Kw * φ x := fun x hx ↦ by
    have hw_le : w x ≤ 2 * a * Λ * M := by
      rw [hw.2 hx]
      exact ideOp_le_bound ha.le hx hΛ_pos.le hk hFb
    calc w x ≤ 2 * a * Λ * M + 1 := by linarith
      _ = Kw * cφ := by dsimp [Kw]; rw [div_mul_cancel₀ _ hcφ_pos.ne']
      _ ≤ Kw * φ x := mul_le_mul_of_nonneg_left (hφ_bounds x hx).1 hKw_pos.le
  have hFm := measurable_of_isSublinearGrowth hF₃
  have hφ_int : Integrable φ (omegaMeasure a) := hφ_memLp.integrable one_le_two
  have h_pow : ∀ n : ℕ, ∀ x ∈ Set.Ioo (-a) a, w x ≤ θ ^ n * (Kw * φ x) := fun n ↦ by
    induction n with
    | zero => simpa only [pow_zero, one_mul] using h_base
    | succ n ih =>
      intro x hx
      have hint_Fw := integrable_kernel_mul_of_bounded hx hk hFm hFb hw.1
      have hint_kφ := integrable_kernel_mul_bound hx hk hφ_memLp.aestronglyMeasurable hφ_int
      have hC_nn : 0 ≤ θ ^ (n + 1) * Kw := mul_nonneg (pow_nonneg hθ_pos.le _) hKw_pos.le
      calc w x = ideOp a k F w x := hw.2 hx
        _ = ∫ y, k x y * F (w y) ∂(omegaMeasure a) := ideOp_apply _ _ _ _ _
        _ ≤ ∫ y, (θ * r₀ * θ ^ n * Kw) * (k x y * φ y) ∂(omegaMeasure a) := by
            refine integral_mono_ae hint_Fw (hint_kφ.const_mul _) ?_
            filter_upwards [mem_Ioo_ae_omegaMeasure a] with y hy
            have hk_nn : 0 ≤ k x y := hδ.le.trans (hk.1 x hx y hy).1.le
            have h1 : F (w y) ≤ θ * (r₀ * w y) := hF_le_θ y hy
            have h2 : w y ≤ θ ^ n * (Kw * φ y) := ih y hy
            have h3 : θ * (r₀ * w y) ≤ θ * (r₀ * (θ ^ n * (Kw * φ y))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hr₀_pos.le) hθ_pos.le
            calc k x y * F (w y) ≤ k x y * (θ * (r₀ * (θ ^ n * (Kw * φ y)))) :=
                  mul_le_mul_of_nonneg_left (h1.trans h3) hk_nn
              _ = (θ * r₀ * θ ^ n * Kw) * (k x y * φ y) := by ring
        _ = (θ * r₀ * θ ^ n * Kw) * ∫ y, k x y * φ y ∂(omegaMeasure a) :=
            integral_const_mul _ _
        _ = (θ ^ (n + 1) * Kw) * (r₀ * ∫ y, k x y * φ y ∂(omegaMeasure a)) := by
            rw [pow_succ]; ring
        _ = (θ ^ (n + 1) * Kw) * (lam * φ x) := by rw [← hφ_eig x hx]
        _ ≤ (θ ^ (n + 1) * Kw) * (1 * φ x) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hlam (hcφ_pos.le.trans (hφ_bounds x hx).1)) hC_nn
        _ = θ ^ (n + 1) * (Kw * φ x) := by ring
  have htend : Tendsto (fun n ↦ θ ^ n * (Kw * φ z)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ_lt).mul_const (Kw * φ z)
  have hwz_le : w z ≤ 0 := ge_of_tendsto' htend fun n ↦ h_pow n z hz
  linarith [hcw_pos.trans_le (hcw_le z hz)]

private theorem extinction_of_sublinear_of_gelfandRadius_le_one {a δ Λ M r₀ : ℝ}
    {k : ℝ → ℝ → ℝ} {F u₀ : ℝ → ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hk : IsPiecewiseContinuousKernel a δ Λ k) (hFc : ContinuousOn F (Set.Ici 0))
    (hFb : ∀ y, 0 ≤ F y ∧ F y ≤ M) (hF₃ : IsSublinearGrowth F r₀) (hF0 : F 0 = 0)
    (hlam : gelfandRadius (ideLinearOp a r₀ δ Λ k ha hk) ≤ 1)
    (hu₀ : MemPiecewiseContinuousL2 a u₀) :
    (MemPiecewiseContinuousL2 a 0 ∧ IsStationarySolution a k F 0 ∧
      ∀ w : ℝ → ℝ, MemPiecewiseContinuousL2 a w → IsStationarySolution a k F w →
        Set.EqOn w 0 (Set.Ioo (-a) a)) ∧
      ∃ hu_mem : ∀ n : ℕ, MemLp ((ideOp a k F)^[n] u₀) 2 (omegaMeasure a),
        Tendsto (fun n ↦ (hu_mem n).toLp ((ideOp a k F)^[n] u₀)) atTop (𝓝 0) := by
  have huniq : ∀ w : ℝ → ℝ, MemPiecewiseContinuousL2 a w → IsStationarySolution a k F w →
      Set.EqOn w 0 (Set.Ioo (-a) a) := fun w _ hw ↦
    convergence_to_equil_core ha hδ hk hFb hF₃ hF0 hlam hw
  obtain ⟨hΛ_pos, _⟩ := upperBound_pos_of_kernel ha hδ hk hFb
  obtain ⟨N, w, hN_gt, _, hw_stat, _, hlim_N⟩ :=
    upper_orbit_converges ha hδ hk hFc hFb hF₃
  have hw_zero : Set.EqOn w 0 (Set.Ioo (-a) a) :=
    convergence_to_equil_core ha hδ hk hFb hF₃ hF0 hlam hw_stat
  have hFm := measurable_of_isSublinearGrowth hF₃
  have hF_mono := monotone_of_isSublinearGrowth hF₃
  have hN_meas : AEStronglyMeasurable (fun _ : ℝ ↦ N) (omegaMeasure a) :=
    aestronglyMeasurable_const
  have hu₁_meas : AEStronglyMeasurable (ideOp a k F u₀) (omegaMeasure a) :=
    (memLp_ideOp ha hk hFm hFb hu₀.aestronglyMeasurable).aestronglyMeasurable
  have hu₁_le_N : ∀ x ∈ Set.Ioo (-a) a, ideOp a k F u₀ x ≤ N := fun x hx ↦
    (ideOp_le_bound ha.le hx hΛ_pos.le hk hFb).trans hN_gt.le
  have h_le_N : ∀ m : ℕ, ∀ x ∈ Set.Ioo (-a) a,
      (ideOp a k F)^[m + 1] u₀ x ≤ (ideOp a k F)^[m] (fun _ ↦ N) x := fun m x hx ↦ by
    rw [Function.iterate_succ_apply]
    exact ideOp_iterate_mono_on ha hδ.le hk hFm hFb hF_mono hu₁_meas hN_meas hu₁_le_N m x hx
  have h_nn : ∀ m : ℕ, ∀ x ∈ Set.Ioo (-a) a, 0 ≤ (ideOp a k F)^[m + 1] u₀ x := fun m x hx ↦ by
    rw [Function.iterate_succ_apply']
    exact ideOp_nonneg hx hδ.le hk fun y ↦ (hFb y).1
  have hu_lim : ∀ x ∈ Set.Ioo (-a) a,
      Tendsto (fun n ↦ (ideOp a k F)^[n] u₀ x) atTop (𝓝 0) := fun x hx ↦ by
    rw [← tendsto_add_atTop_iff_nat 1]
    have hlim_0 : Tendsto (fun m ↦ (ideOp a k F)^[m] (fun _ ↦ N) x) atTop (𝓝 0) := by
      simpa only [hw_zero hx, Pi.zero_apply] using hlim_N x hx
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_0
      (fun m ↦ h_nn m x hx) (fun m ↦ h_le_N m x hx)
  have hu_mem : ∀ n : ℕ, MemLp ((ideOp a k F)^[n] u₀) 2 (omegaMeasure a) := fun n ↦
    (memPiecewiseContinuousL2_ideOp_iterate ha hk hFm hFb hu₀ n).1
  have h0_mem : MemLp (0 : ℝ → ℝ) 2 (omegaMeasure a) := MemLp.zero
  have htoLp := tendsto_toLp_ideOp_iterate_of_tendsto ha hk hFm hFb hu_mem h0_mem hu_lim
  rw [MemLp.toLp_zero] at htoLp
  exact ⟨⟨memPiecewiseContinuousL2_zero a, isStationarySolution_zero hF0, huniq⟩, hu_mem, htoLp⟩

end Helpers

/-! ### Theorem 1: Extinction for $\lambda_0 \le 1$ ($F(0) = 0$) -/

section Extinction

/-- Extinction regime when the principal eigenvalue is at most `1`: assuming `0 < a`, `0 < δ`,
`IsPiecewiseContinuousKernel a δ Λ k`, `IsBoundedContinuousNonneg F M`,
`IsGrowthNonlinearity F r₀`, `F 0 = 0`, `gelfandRadius (ideLinearOp a r₀ δ Λ k ha hk) ≤ 1`, and
`MemPiecewiseContinuousL2 a u₀`, `0` is a stationary solution satisfying
`MemPiecewiseContinuousL2 a` and is unique on `Set.Ioo (-a) a` among stationary solutions
satisfying `MemPiecewiseContinuousL2 a`, and `(ideOp a k F)^[n] u₀` converges to `0` in
`Lp ℝ 2 (omegaMeasure a)`. -/
theorem convergence_to_equil {a δ Λ M r₀ : ℝ} {k : ℝ → ℝ → ℝ} {F u₀ : ℝ → ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hk : IsPiecewiseContinuousKernel a δ Λ k)
    (hF₂ : IsBoundedContinuousNonneg F M) (hF₃ : IsGrowthNonlinearity F r₀)
    (hF0 : F 0 = 0) (hlam : gelfandRadius (ideLinearOp a r₀ δ Λ k ha hk) ≤ 1)
    (hu₀ : MemPiecewiseContinuousL2 a u₀) :
    (MemPiecewiseContinuousL2 a 0 ∧ IsStationarySolution a k F 0 ∧
      ∀ w : ℝ → ℝ, MemPiecewiseContinuousL2 a w → IsStationarySolution a k F w →
        Set.EqOn w 0 (Set.Ioo (-a) a)) ∧
      ∃ hu_mem : ∀ n : ℕ, MemLp ((ideOp a k F)^[n] u₀) 2 (omegaMeasure a),
        Tendsto (fun n ↦ (hu_mem n).toLp ((ideOp a k F)^[n] u₀)) atTop (𝓝 0) :=
  extinction_of_sublinear_of_gelfandRadius_le_one ha hδ hk hF₂.1.continuousOn hF₂.2 hF₃.1 hF0 hlam
    hu₀

end Extinction

/-! ### Mortality spectral-radius bound and Corollary 1 ($r_0 \le 1$) -/

section MortalityAndCorollary

/-- Sub-unit mortality spectral-radius bound: if `0 < a`, `0 < δ`, `0 ≤ r₀`,
`IsPiecewiseContinuousKernel a δ Λ k`, and `∫ y, k x y ∂(omegaMeasure a) ≤ 1` for every
`x ∈ Set.Ioo (-a) a`, then `gelfandRadius (ideLinearOp a r₀ δ Λ k ha hk) ≤ r₀`. -/
theorem gelfandRadius_ideLinearOp_le_of_integral_le_one {a r₀ δ Λ : ℝ} {k : ℝ → ℝ → ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hr₀ : 0 ≤ r₀) (hk : IsPiecewiseContinuousKernel a δ Λ k)
    (hmort : ∀ x ∈ Set.Ioo (-a) a, ∫ y, k x y ∂(omegaMeasure a) ≤ 1) :
    gelfandRadius (ideLinearOp a r₀ δ Λ k ha hk) ≤ r₀ := by
  rcases eq_or_lt_of_le hr₀ with rfl | hr₀_pos
  · have hT0 : ideLinearOp a 0 δ Λ k ha hk = 0 := by
      ext1 u
      refine Lp.ext ?_
      refine (coeFn_ideLinearOp a 0 δ Λ k ha hk u).trans ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (omegaMeasure a)] with x hx0
      change 0 * ∫ y, k x y * u y ∂(omegaMeasure a) = ⇑(0 : Lp ℝ 2 (omegaMeasure a)) x
      rw [zero_mul, hx0, Pi.zero_apply]
    rw [hT0]
    refine le_of_tendsto
      (tendsto_gelfandRadius (0 : Lp ℝ 2 (omegaMeasure a) →L[ℝ] Lp ℝ 2 (omegaMeasure a))) ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    simp only [zero_pow hn, norm_zero]
    rw [Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hn))]
  · obtain ⟨φ, cφ, κφ, hcφ_pos, _, hφ_memLp, hφ_bounds, hφ_eig⟩ :=
      exists_pos_bounded_eigenfunction_ideLinearOp ha hδ hr₀_pos hk
    let lam : ℝ := gelfandRadius (ideLinearOp a r₀ δ Λ k ha hk)
    have hlam_pos : 0 < lam := gelfandRadius_ideLinearOp_pos ha hδ hr₀_pos hk
    let S : Set ℝ := φ '' Set.Ioo (-a) a
    have hS_ne : S.Nonempty := ⟨φ 0, 0, zero_mem_Ioo_of_pos ha, rfl⟩
    have hS_bdd : BddAbove S := ⟨κφ, by rintro _ ⟨x, hx, rfl⟩; exact (hφ_bounds x hx).2⟩
    let κ₀ : ℝ := sSup S
    have hκ₀_pos : 0 < κ₀ :=
      hcφ_pos.trans_le ((hφ_bounds 0 (zero_mem_Ioo_of_pos ha)).1.trans
        (le_csSup hS_bdd ⟨0, zero_mem_Ioo_of_pos ha, rfl⟩))
    have hφ_int : Integrable φ (omegaMeasure a) := hφ_memLp.integrable one_le_two
    have hφ_le_quot : ∀ x ∈ Set.Ioo (-a) a, φ x ≤ (r₀ * κ₀) / lam := fun x hx ↦ by
      refine (le_div_iff₀' hlam_pos).mpr ?_
      have hk_int := integrable_kernel_slice hx hk
      have hkφ_int := integrable_kernel_mul_bound hx hk hφ_memLp.aestronglyMeasurable hφ_int
      have hint_nn : 0 ≤ ∫ y, k x y ∂(omegaMeasure a) :=
        integral_nonneg_of_ae ((mem_Ioo_ae_omegaMeasure a).mono fun y hy ↦
          hδ.le.trans (hk.1 x hx y hy).1.le)
      calc lam * φ x = r₀ * ∫ y, k x y * φ y ∂(omegaMeasure a) := hφ_eig x hx
        _ ≤ r₀ * ∫ y, κ₀ * k x y ∂(omegaMeasure a) := by
            refine mul_le_mul_of_nonneg_left (integral_mono_ae hkφ_int (hk_int.const_mul κ₀) ?_)
              hr₀_pos.le
            filter_upwards [mem_Ioo_ae_omegaMeasure a] with y hy
            have hk_nn : 0 ≤ k x y := hδ.le.trans (hk.1 x hx y hy).1.le
            have hφ_le : φ y ≤ κ₀ := le_csSup hS_bdd ⟨y, hy, rfl⟩
            calc k x y * φ y ≤ k x y * κ₀ := mul_le_mul_of_nonneg_left hφ_le hk_nn
              _ = κ₀ * k x y := mul_comm _ _
        _ = r₀ * (κ₀ * ∫ y, k x y ∂(omegaMeasure a)) := by rw [integral_const_mul]
        _ ≤ r₀ * (κ₀ * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmort x hx) hκ₀_pos.le)
              hr₀_pos.le
        _ = r₀ * κ₀ := by ring
    have hκ₀_le : κ₀ ≤ (r₀ * κ₀) / lam := by
      refine csSup_le hS_ne ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hφ_le_quot x hx
    exact le_of_mul_le_mul_right ((le_div_iff₀' hlam_pos).mp hκ₀_le) hκ₀_pos

/-- Under `0 < a`, `0 < δ`, `0 ≤ r₀`, `r₀ ≤ 1`, `IsPiecewiseContinuousKernel a δ Λ k`, and sub-unit
mortality `∀ x ∈ Set.Ioo (-a) a, ∫ y, k x y ∂(omegaMeasure a) ≤ 1`,
`gelfandRadius (ideLinearOp a r₀ δ Λ k ha hk) ≤ 1`. -/
theorem gelfandRadius_ideLinearOp_le_one {a r₀ δ Λ : ℝ} {k : ℝ → ℝ → ℝ} (ha : 0 < a)
    (hδ : 0 < δ) (hr₀_nn : 0 ≤ r₀) (hr₀_le : r₀ ≤ 1)
    (hk : IsPiecewiseContinuousKernel a δ Λ k)
    (hmort : ∀ x ∈ Set.Ioo (-a) a, ∫ y, k x y ∂(omegaMeasure a) ≤ 1) :
    gelfandRadius (ideLinearOp a r₀ δ Λ k ha hk) ≤ 1 :=
  (gelfandRadius_ideLinearOp_le_of_integral_le_one ha hδ hr₀_nn hk hmort).trans hr₀_le

/-- Extinction under sub-unit mortality and `r₀ ≤ 1`: assuming `0 < a`, `0 < δ`,
`IsPiecewiseContinuousKernel a δ Λ k`, `IsBoundedContinuousNonneg F M`, `IsSublinearGrowth F r₀`,
`∀ x ∈ Set.Ioo (-a) a, ∫ y, k x y ∂(omegaMeasure a) ≤ 1`, `F 0 = 0`, `r₀ ≤ 1`, and
`MemPiecewiseContinuousL2 a u₀`, `0` is a stationary solution satisfying
`MemPiecewiseContinuousL2 a` and is unique on `Set.Ioo (-a) a` among stationary solutions
satisfying `MemPiecewiseContinuousL2 a`, and `(ideOp a k F)^[n] u₀` converges to `0` in
`Lp ℝ 2 (omegaMeasure a)`. -/
theorem r0_theorem {a δ Λ M r₀ : ℝ} {k : ℝ → ℝ → ℝ} {F u₀ : ℝ → ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hk : IsPiecewiseContinuousKernel a δ Λ k)
    (hF₂ : IsBoundedContinuousNonneg F M) (hF₃ : IsSublinearGrowth F r₀)
    (hmort : ∀ x ∈ Set.Ioo (-a) a, ∫ y, k x y ∂(omegaMeasure a) ≤ 1)
    (hF0 : F 0 = 0) (hr₀ : r₀ ≤ 1) (hu₀ : MemPiecewiseContinuousL2 a u₀) :
    (MemPiecewiseContinuousL2 a 0 ∧ IsStationarySolution a k F 0 ∧
      ∀ w : ℝ → ℝ, MemPiecewiseContinuousL2 a w → IsStationarySolution a k F w →
        Set.EqOn w 0 (Set.Ioo (-a) a)) ∧
      ∃ hu_mem : ∀ n : ℕ, MemLp ((ideOp a k F)^[n] u₀) 2 (omegaMeasure a),
        Tendsto (fun n ↦ (hu_mem n).toLp ((ideOp a k F)^[n] u₀)) atTop (𝓝 0) := by
  have hr₀_pos : 0 < r₀ := deriv_pos_of_isSublinearGrowth hF₃ hF0
  have hlam : gelfandRadius (ideLinearOp a r₀ δ Λ k ha hk) ≤ 1 :=
    gelfandRadius_ideLinearOp_le_one ha hδ hr₀_pos.le hr₀ hk hmort
  exact extinction_of_sublinear_of_gelfandRadius_le_one ha hδ hk hF₂.1.continuousOn hF₂.2 hF₃ hF0
    hlam hu₀

end MortalityAndCorollary

/-! ### Theorem 2: Persistence for $\lambda_0 > 1$ ($F(0) = 0$) -/

section Persistence

/-- Persistence regime for `F 0 = 0` when the principal eigenvalue exceeds `1`: assuming `0 < a`,
`0 < δ`, `IsPiecewiseContinuousKernel a δ Λ k`, `IsBoundedContinuousNonneg F M`,
`IsGrowthNonlinearity F r₀`, `F 0 = 0`, `MemPiecewiseContinuousL2 a u₀`,
`∀ x ∈ Set.Ioo (-a) a, 0 ≤ u₀ x`, `¬ u₀ =ᵐ[omegaMeasure a] 0`, and
`1 < gelfandRadius (ideLinearOp a r₀ δ Λ k ha hk)`, there exists a stationary solution `w`
satisfying `MemPiecewiseContinuousL2 a w` and `∀ x ∈ Set.Ioo (-a) a, 0 < w x`, unique on
`Set.Ioo (-a) a` among stationary solutions nonzero at some point of `Set.Ioo (-a) a`, such that
`(ideOp a k F)^[n] u₀` converges to `w` in `Lp ℝ 2 (omegaMeasure a)`. -/
theorem nonzero_equilibrium {a δ Λ M r₀ : ℝ} {k : ℝ → ℝ → ℝ} {F u₀ : ℝ → ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hk : IsPiecewiseContinuousKernel a δ Λ k)
    (hF₂ : IsBoundedContinuousNonneg F M) (hF₃ : IsGrowthNonlinearity F r₀)
    (hF0 : F 0 = 0) (hu₀ : MemPiecewiseContinuousL2 a u₀)
    (hu₀_nn : ∀ x ∈ Set.Ioo (-a) a, 0 ≤ u₀ x)
    (hu₀_ne : ¬ u₀ =ᵐ[omegaMeasure a] 0)
    (hlam : 1 < gelfandRadius (ideLinearOp a r₀ δ Λ k ha hk)) :
    ∃ (w : ℝ → ℝ) (hw_mem : MemLp w 2 (omegaMeasure a))
      (hu_mem : ∀ n : ℕ, MemLp ((ideOp a k F)^[n] u₀) 2 (omegaMeasure a)),
      MemPiecewiseContinuousL2 a w ∧
      IsStationarySolution a k F w ∧
      (∀ x ∈ Set.Ioo (-a) a, 0 < w x) ∧
      (∀ v : ℝ → ℝ, IsStationarySolution a k F v → (∃ x ∈ Set.Ioo (-a) a, v x ≠ 0) →
        Set.EqOn v w (Set.Ioo (-a) a)) ∧
      Tendsto (fun n ↦ (hu_mem n).toLp ((ideOp a k F)^[n] u₀))
        atTop (𝓝 (hw_mem.toLp w)) := by
  have hFm := measurable_of_isSublinearGrowth hF₃.1
  have hF_mono := monotone_of_isSublinearGrowth hF₃.1
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hF₃.2
  obtain ⟨φ, cφ, κφ, hcφ_pos, _, hφ_memLp, hφ_bounds, hφ_eig⟩ :=
    exists_pos_bounded_eigenfunction_ideLinearOp ha hδ hr₀_pos hk
  let lam : ℝ := gelfandRadius (ideLinearOp a r₀ δ Λ k ha hk)
  change 1 < lam at hlam
  let q : ℝ := (1 + lam) / 2
  have hq_gt_one : 1 < q := by dsimp [q]; linarith
  have hq_lt_lam : q < lam := by dsimp [q]; linarith
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  have hslope : Tendsto (fun t : ℝ ↦ (F t - F 0) / t) (𝓝[>] 0) (𝓝 r₀) := by
    have hs := (hasDerivWithinAt_iff_tendsto_slope.mp hF₃.1.2.2.1).mono_left
      (nhdsWithin_mono 0 (Set.subset_sdiff_singleton Set.Ioi_subset_Ici_self
        (Set.mem_Ioi.not.mpr (lt_irrefl 0))))
    change Tendsto (fun t : ℝ ↦ slope F 0 t) (𝓝[>] 0) (𝓝 r₀) at hs
    simpa [slope_def_field] using hs
  have hthr_lt : r₀ * (q / lam) < r₀ := by
    have hq_div : q / lam < 1 := (div_lt_one hlam_pos).mpr hq_lt_lam
    nlinarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁_spec⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hslope (r₀ - r₀ * (q / lam)) (sub_pos.mpr hthr_lt)
  have hInt_u₀_pos : 0 < ∫ y, F (u₀ y) ∂(omegaMeasure a) :=
    integral_F_pos_of_ae_nonneg_ne_zero hF₂.2 hF₃.1 hu₀.aestronglyMeasurable hu₀_nn hu₀_ne
  let I₀ : ℝ := δ * ∫ y, F (u₀ y) ∂(omegaMeasure a)
  have hI₀_pos : 0 < I₀ := mul_pos hδ hInt_u₀_pos
  have hu₁_ge_I₀ : ∀ x ∈ Set.Ioo (-a) a, I₀ ≤ ideOp a k F u₀ x := fun x hx ↦ by
    have hIntFu₀ := integrable_F_apply_of_bounded hFm hF₂.2 hu₀.aestronglyMeasurable
    rw [ideOp_apply, show I₀ = ∫ y, δ * F (u₀ y) ∂(omegaMeasure a) from
      (integral_const_mul _ _).symm]
    refine integral_mono_ae (hIntFu₀.const_mul δ)
      (integrable_kernel_mul_of_bounded hx hk hFm hF₂.2 hu₀.aestronglyMeasurable) ?_
    filter_upwards [mem_Ioo_ae_omegaMeasure a] with y hy
    exact mul_le_mul_of_nonneg_right (hk.1 x hx y hy).1.le (hF₂.2 (u₀ y)).1
  have hκφ_pos : 0 < κφ :=
    hcφ_pos.trans_le ((hφ_bounds 0 (zero_mem_Ioo_of_pos ha)).1.trans
      (hφ_bounds 0 (zero_mem_Ioo_of_pos ha)).2)
  let ε : ℝ := min (δ₁ / 2) I₀ / κφ
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  let φ_ε : ℝ → ℝ := fun y ↦ ε * φ y
  have hφ_ε_meas : AEStronglyMeasurable φ_ε (omegaMeasure a) :=
    hφ_memLp.aestronglyMeasurable.const_mul ε
  have hφ_ε_pos : ∀ y ∈ Set.Ioo (-a) a, 0 < φ_ε y := fun y hy ↦
    mul_pos hε_pos (hcφ_pos.trans_le (hφ_bounds y hy).1)
  have hφ_ε_le_I₀ : ∀ y ∈ Set.Ioo (-a) a, φ_ε y ≤ I₀ := fun y hy ↦ by
    calc φ_ε y = ε * φ y := rfl
      _ ≤ ε * κφ := mul_le_mul_of_nonneg_left (hφ_bounds y hy).2 hε_pos.le
      _ = min (δ₁ / 2) I₀ := div_mul_cancel₀ _ hκφ_pos.ne'
      _ ≤ I₀ := min_le_right _ _
  have hφ_ε_lt_δ₁ : ∀ y ∈ Set.Ioo (-a) a, φ_ε y < δ₁ := fun y hy ↦ by
    calc φ_ε y ≤ ε * κφ := mul_le_mul_of_nonneg_left (hφ_bounds y hy).2 hε_pos.le
      _ = min (δ₁ / 2) I₀ := div_mul_cancel₀ _ hκφ_pos.ne'
      _ ≤ δ₁ / 2 := min_le_left _ _
      _ < δ₁ := half_lt_self hδ₁_pos
  have hφ_int : Integrable φ (omegaMeasure a) := hφ_memLp.integrable one_le_two
  have hφ_ε_sub : ∀ x ∈ Set.Ioo (-a) a, φ_ε x ≤ ideOp a k F φ_ε x := fun x hx ↦ by
    have hkφ_int := integrable_kernel_mul_bound hx hk hφ_memLp.aestronglyMeasurable hφ_int
    have hkFφ_int := integrable_kernel_mul_of_bounded hx hk hFm hF₂.2 hφ_ε_meas
    have hmul_nn : 0 ≤ ε * (r₀ * (q / lam)) := by positivity
    calc φ_ε x ≤ q * φ_ε x := le_mul_of_one_le_left (hφ_ε_pos x hx).le hq_gt_one.le
      _ = (q / lam) * ε * (lam * φ x) := by dsimp [φ_ε]; field_simp [hlam_pos.ne']
      _ = (ε * (r₀ * (q / lam))) * ∫ y, k x y * φ y ∂(omegaMeasure a) := by
          rw [hφ_eig x hx]; ring
      _ = ∫ y, (ε * (r₀ * (q / lam))) * (k x y * φ y) ∂(omegaMeasure a) :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ y, k x y * F (φ_ε y) ∂(omegaMeasure a) := by
          refine integral_mono_ae (hkφ_int.const_mul _) hkFφ_int ?_
          filter_upwards [mem_Ioo_ae_omegaMeasure a] with y hy
          have hk_nn : 0 ≤ k x y := hδ.le.trans (hk.1 x hx y hy).1.le
          have hy_pos : 0 < φ_ε y := hφ_ε_pos y hy
          have hy_lt : φ_ε y < δ₁ := hφ_ε_lt_δ₁ y hy
          have hdist_y : dist (φ_ε y) 0 < δ₁ := by
            simpa only [Real.dist_eq, sub_zero, abs_of_pos hy_pos] using hy_lt
          have hball_y := hδ₁_spec hy_pos hdist_y
          rw [Real.dist_eq, abs_lt] at hball_y
          have hslope_y : r₀ * (q / lam) < (F (φ_ε y) - F 0) / φ_ε y := by linarith [hball_y.1]
          rw [hF0, sub_zero, lt_div_iff₀ hy_pos] at hslope_y
          calc (ε * (r₀ * (q / lam))) * (k x y * φ y)
              = k x y * ((r₀ * (q / lam)) * (ε * φ y)) := by ring
            _ ≤ k x y * F (φ_ε y) := mul_le_mul_of_nonneg_left hslope_y.le hk_nn
      _ = ideOp a k F φ_ε x := (ideOp_apply _ _ _ _ _).symm
  obtain ⟨hΛ_pos, _⟩ := upperBound_pos_of_kernel ha hδ hk hF₂.2
  obtain ⟨N, w_up, hN_gt, _, hw_up_stat, _, hlim_N⟩ :=
    upper_orbit_converges ha hδ hk hF₂.1.continuousOn hF₂.2 hF₃.1
  have h_mono := monotone_ideOp_iterate ha hδ.le hk hFm hF₂.2 hF_mono hφ_ε_meas hφ_ε_sub
  have h_ub : ∀ m : ℕ, ∀ x ∈ Set.Ioo (-a) a, (ideOp a k F)^[m] φ_ε x ≤ N
    | 0, x, hx => (hφ_ε_le_I₀ x hx).trans ((hu₁_ge_I₀ x hx).trans
        ((ideOp_le_bound ha.le hx hΛ_pos.le hk hF₂.2).trans hN_gt.le))
    | m + 1, x, hx => by
        rw [Function.iterate_succ_apply']
        exact (ideOp_le_bound ha.le hx hΛ_pos.le hk hF₂.2).trans hN_gt.le
  let w : ℝ → ℝ := fun x ↦ ⨆ n : ℕ, (ideOp a k F)^[n] φ_ε x
  have hw_lim : ∀ x ∈ Set.Ioo (-a) a,
      Tendsto (fun n ↦ (ideOp a k F)^[n] φ_ε x) atTop (𝓝 (w x)) := fun x hx ↦ by
    have hbdd : BddAbove (Set.range fun n ↦ (ideOp a k F)^[n] φ_ε x) :=
      ⟨N, by rintro _ ⟨n, rfl⟩; exact h_ub n x hx⟩
    exact tendsto_atTop_ciSup (fun m n hmn ↦ h_mono hmn x hx) hbdd
  have hw_stat := isStationarySolution_of_tendsto_ideOp_iterate
    ha hδ.le hk hF₂.1.continuousOn hFm hF₂.2 hφ_ε_meas hw_lim
  have hw_pos : ∀ x ∈ Set.Ioo (-a) a, 0 < w x := fun x hx ↦
    (hφ_ε_pos x hx).trans_le (ge_of_tendsto (hw_lim x hx)
      (Eventually.of_forall fun n ↦ h_mono (Nat.zero_le n) x hx))
  have hw_pc : MemPiecewiseContinuousL2 a w :=
    stationarySolution_memPiecewiseContinuousL2 ha hk hFm hF₂.2 hw_stat
  have h0 := zero_mem_Ioo_of_pos ha
  have hw_up_pos : 0 < w_up 0 := by
    have h_le : ∀ n : ℕ, (ideOp a k F)^[n] φ_ε 0 ≤ (ideOp a k F)^[n] (fun _ ↦ N) 0 := fun n ↦
      ideOp_iterate_mono_on ha hδ.le hk hFm hF₂.2 hF_mono hφ_ε_meas aestronglyMeasurable_const
        (fun y hy ↦ h_ub 0 y hy) n 0 h0
    exact (hw_pos 0 h0).trans_le (le_of_tendsto_of_tendsto (hw_lim 0 h0) (hlim_N 0 h0)
      (Eventually.of_forall h_le))
  have hw_up_eq : Set.EqOn w_up w (Set.Ioo (-a) a) :=
    stationarySolution_eqOn_of_ne_zero_aestronglyMeasurable ha hδ hk hF₂.2 hF₃.1 hw_up_stat
      hw_stat ⟨0, h0, hw_up_pos.ne'⟩ ⟨0, h0, (hw_pos 0 h0).ne'⟩
  have huniq : ∀ v : ℝ → ℝ, IsStationarySolution a k F v → (∃ x ∈ Set.Ioo (-a) a, v x ≠ 0) →
      Set.EqOn v w (Set.Ioo (-a) a) := fun v hv hv_ne ↦
    stationarySolution_eqOn_of_ne_zero_aestronglyMeasurable ha hδ hk hF₂.2 hF₃.1 hv hw_stat
      hv_ne ⟨0, h0, (hw_pos 0 h0).ne'⟩
  have hu₁_meas := (memLp_ideOp ha hk hFm hF₂.2 hu₀.aestronglyMeasurable).aestronglyMeasurable
  have hu₁_ge : ∀ x ∈ Set.Ioo (-a) a, φ_ε x ≤ ideOp a k F u₀ x := fun x hx ↦
    (hφ_ε_le_I₀ x hx).trans (hu₁_ge_I₀ x hx)
  have hu₁_le : ∀ x ∈ Set.Ioo (-a) a, ideOp a k F u₀ x ≤ N := fun x hx ↦
    (ideOp_le_bound ha.le hx hΛ_pos.le hk hF₂.2).trans hN_gt.le
  have hu_lim : ∀ x ∈ Set.Ioo (-a) a,
      Tendsto (fun n ↦ (ideOp a k F)^[n] u₀ x) atTop (𝓝 (w x)) := fun x hx ↦ by
    rw [← tendsto_add_atTop_iff_nat 1]
    have hlow : ∀ m : ℕ, (ideOp a k F)^[m] φ_ε x ≤ (ideOp a k F)^[m + 1] u₀ x := fun m ↦ by
      rw [Function.iterate_succ_apply]
      exact ideOp_iterate_mono_on ha hδ.le hk hFm hF₂.2 hF_mono hφ_ε_meas hu₁_meas hu₁_ge m x hx
    have hhigh : ∀ m : ℕ, (ideOp a k F)^[m + 1] u₀ x ≤ (ideOp a k F)^[m] (fun _ ↦ N) x :=
      fun m ↦ by
        rw [Function.iterate_succ_apply]
        exact ideOp_iterate_mono_on ha hδ.le hk hFm hF₂.2 hF_mono hu₁_meas
          aestronglyMeasurable_const hu₁_le m x hx
    have hlim_N' : Tendsto (fun m ↦ (ideOp a k F)^[m] (fun _ ↦ N) x) atTop (𝓝 (w x)) := by
      simpa only [hw_up_eq hx] using hlim_N x hx
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hw_lim x hx) hlim_N' hlow hhigh
  have hu_mem : ∀ n : ℕ, MemLp ((ideOp a k F)^[n] u₀) 2 (omegaMeasure a) := fun n ↦
    (memPiecewiseContinuousL2_ideOp_iterate ha hk hFm hF₂.2 hu₀ n).1
  exact ⟨w, hw_pc.1, hu_mem, hw_pc, hw_stat, hw_pos, huniq,
    tendsto_toLp_ideOp_iterate_of_tendsto ha hk hFm hF₂.2 hu_mem hw_pc.1 hu_lim⟩

end Persistence

/-! ### Theorem 3: Unconditional persistence for $F(0) > 0$ -/

section UnconditionalPersistence

/-- Unconditional persistence regime when `0 < F 0`: assuming `0 < a`, `0 < δ`,
`IsPiecewiseContinuousKernel a δ Λ k`, `IsBoundedRightContinuousNonneg F M`,
`IsGrowthNonlinearity F r₀`, `0 < F 0`, and `MemPiecewiseContinuousL2 a u₀`, there exists a
stationary solution `w` satisfying `MemPiecewiseContinuousL2 a w` and
`∀ x ∈ Set.Ioo (-a) a, 0 < w x`, unique on `Set.Ioo (-a) a` among all stationary solutions, such
that `(ideOp a k F)^[n] u₀` converges to `w` in `Lp ℝ 2 (omegaMeasure a)`. -/
theorem case_F_zero_pos {a δ Λ M r₀ : ℝ} {k : ℝ → ℝ → ℝ} {F u₀ : ℝ → ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hk : IsPiecewiseContinuousKernel a δ Λ k)
    (hF₂ : IsBoundedRightContinuousNonneg F M) (hF₃ : IsGrowthNonlinearity F r₀)
    (hF0 : 0 < F 0) (hu₀ : MemPiecewiseContinuousL2 a u₀) :
    ∃ (w : ℝ → ℝ) (hw_mem : MemLp w 2 (omegaMeasure a))
      (hu_mem : ∀ n : ℕ, MemLp ((ideOp a k F)^[n] u₀) 2 (omegaMeasure a)),
      MemPiecewiseContinuousL2 a w ∧
      IsStationarySolution a k F w ∧
      (∀ x ∈ Set.Ioo (-a) a, 0 < w x) ∧
      (∀ v : ℝ → ℝ, IsStationarySolution a k F v → Set.EqOn v w (Set.Ioo (-a) a)) ∧
      Tendsto (fun n ↦ (hu_mem n).toLp ((ideOp a k F)^[n] u₀))
        atTop (𝓝 (hw_mem.toLp w)) := by
  have hFm := measurable_of_isSublinearGrowth hF₃.1
  have hF_mono := monotone_of_isSublinearGrowth hF₃.1
  obtain ⟨hΛ_pos, _⟩ := upperBound_pos_of_kernel ha hδ hk hF₂.2
  obtain ⟨N, w_up, hN_gt, hN_nn, hw_up_stat, _, hlim_N⟩ :=
    upper_orbit_converges ha hδ hk hF₂.1 hF₂.2 hF₃.1
  have h0_sub : ∀ x ∈ Set.Ioo (-a) a, (0 : ℝ) ≤ ideOp a k F 0 x := fun x hx ↦
    ideOp_nonneg hx hδ.le hk fun y ↦ (hF₂.2 y).1
  have h0_mono := monotone_ideOp_iterate ha hδ.le hk hFm hF₂.2 hF_mono
    aestronglyMeasurable_const h0_sub
  have h0_ub : ∀ m : ℕ, ∀ x ∈ Set.Ioo (-a) a, (ideOp a k F)^[m] 0 x ≤ N
    | 0, _, _ => hN_nn
    | m + 1, x, hx => by
        rw [Function.iterate_succ_apply']
        exact (ideOp_le_bound ha.le hx hΛ_pos.le hk hF₂.2).trans hN_gt.le
  let w : ℝ → ℝ := fun x ↦ ⨆ n : ℕ, (ideOp a k F)^[n] 0 x
  have hw_lim : ∀ x ∈ Set.Ioo (-a) a,
      Tendsto (fun n ↦ (ideOp a k F)^[n] 0 x) atTop (𝓝 (w x)) := fun x hx ↦ by
    have hbdd : BddAbove (Set.range fun n ↦ (ideOp a k F)^[n] 0 x) :=
      ⟨N, by rintro _ ⟨n, rfl⟩; exact h0_ub n x hx⟩
    exact tendsto_atTop_ciSup (fun m n hmn ↦ h0_mono hmn x hx) hbdd
  have hw_stat := isStationarySolution_of_tendsto_ideOp_iterate
    ha hδ.le hk hF₂.1 hFm hF₂.2 aestronglyMeasurable_const hw_lim
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-a) a := zero_mem_Ioo_of_pos ha
  have hw_lb : ∀ x ∈ Set.Ioo (-a) a, 2 * a * δ * F 0 ≤ ideOp a k F 0 x := fun x hx ↦ by
    rw [ideOp_apply]
    have hconst : 2 * a * δ * F 0 = ∫ _ : ℝ, δ * F 0 ∂(omegaMeasure a) := by
      rw [integral_const, smul_eq_mul, omegaMeasure_real_univ ha.le]
      ring
    rw [hconst]
    refine integral_mono_ae (integrable_const _)
      (integrable_kernel_mul_of_bounded hx hk hFm hF₂.2 aestronglyMeasurable_const) ?_
    filter_upwards [mem_Ioo_ae_omegaMeasure a] with y hy
    exact mul_le_mul_of_nonneg_right (hk.1 x hx y hy).1.le hF0.le
  have hw_pos : ∀ x ∈ Set.Ioo (-a) a, 0 < w x := fun x hx ↦ by
    have h1 : 2 * a * δ * F 0 ≤ (ideOp a k F)^[1] 0 x := by
      simpa only [Function.iterate_one] using hw_lb x hx
    have h1_le_w : (ideOp a k F)^[1] 0 x ≤ w x :=
      ge_of_tendsto (hw_lim x hx) (eventually_atTop.mpr ⟨1, fun n hn ↦ h0_mono hn x hx⟩)
    exact (by positivity : 0 < 2 * a * δ * F 0).trans_le (h1.trans h1_le_w)
  have hw_pc : MemPiecewiseContinuousL2 a w :=
    stationarySolution_memPiecewiseContinuousL2 ha hk hFm hF₂.2 hw_stat
  have hw_up_pos : 0 < w_up 0 := by
    have h_le : ∀ n : ℕ, (ideOp a k F)^[n] 0 0 ≤ (ideOp a k F)^[n] (fun _ ↦ N) 0 := fun n ↦
      ideOp_iterate_mono_on ha hδ.le hk hFm hF₂.2 hF_mono aestronglyMeasurable_const
        aestronglyMeasurable_const (fun _ _ ↦ hN_nn) n 0 h0_mem
    exact (hw_pos 0 h0_mem).trans_le (le_of_tendsto_of_tendsto (hw_lim 0 h0_mem) (hlim_N 0 h0_mem)
      (Eventually.of_forall h_le))
  have hw_up_eq : Set.EqOn w_up w (Set.Ioo (-a) a) :=
    stationarySolution_eqOn_of_ne_zero_aestronglyMeasurable ha hδ hk hF₂.2 hF₃.1 hw_up_stat
      hw_stat ⟨0, h0_mem, hw_up_pos.ne'⟩ ⟨0, h0_mem, (hw_pos 0 h0_mem).ne'⟩
  have huniq : ∀ v : ℝ → ℝ, IsStationarySolution a k F v → Set.EqOn v w (Set.Ioo (-a) a) := by
    intro v hv
    have hv_nn := isNonneg_of_isStationarySolution hδ.le hk (fun y ↦ (hF₂.2 y).1) hv
    have hv0_ge : ideOp a k F 0 0 ≤ v 0 := by
      rw [hv.2 h0_mem, ideOp_apply, ideOp_apply]
      refine integral_mono_ae
        (integrable_kernel_mul_of_bounded h0_mem hk hFm hF₂.2 aestronglyMeasurable_const)
        (integrable_kernel_mul_of_bounded h0_mem hk hFm hF₂.2 hv.1) ?_
      filter_upwards [mem_Ioo_ae_omegaMeasure a] with y hy
      exact mul_le_mul_of_nonneg_left (hF_mono (hv_nn y hy))
        (hδ.le.trans (hk.1 0 h0_mem y hy).1.le)
    have hv0_pos : 0 < v 0 := ((by positivity : 0 < 2 * a * δ * F 0).trans_le
      (hw_lb 0 h0_mem)).trans_le hv0_ge
    exact stationarySolution_eqOn_of_ne_zero_aestronglyMeasurable ha hδ hk hF₂.2 hF₃.1 hv hw_stat
      ⟨0, h0_mem, hv0_pos.ne'⟩ ⟨0, h0_mem, (hw_pos 0 h0_mem).ne'⟩
  have hu₁_meas := (memLp_ideOp ha hk hFm hF₂.2 hu₀.aestronglyMeasurable).aestronglyMeasurable
  have hu₁_ge : ∀ x ∈ Set.Ioo (-a) a, 0 ≤ ideOp a k F u₀ x := fun x hx ↦
    ideOp_nonneg hx hδ.le hk fun y ↦ (hF₂.2 y).1
  have hu₁_le : ∀ x ∈ Set.Ioo (-a) a, ideOp a k F u₀ x ≤ N := fun x hx ↦
    (ideOp_le_bound ha.le hx hΛ_pos.le hk hF₂.2).trans hN_gt.le
  have hu_lim : ∀ x ∈ Set.Ioo (-a) a,
      Tendsto (fun n ↦ (ideOp a k F)^[n] u₀ x) atTop (𝓝 (w x)) := fun x hx ↦ by
    rw [← tendsto_add_atTop_iff_nat 1]
    have hlow : ∀ m : ℕ, (ideOp a k F)^[m] 0 x ≤ (ideOp a k F)^[m + 1] u₀ x := fun m ↦ by
      rw [Function.iterate_succ_apply]
      exact ideOp_iterate_mono_on ha hδ.le hk hFm hF₂.2 hF_mono aestronglyMeasurable_const
        hu₁_meas hu₁_ge m x hx
    have hhigh : ∀ m : ℕ, (ideOp a k F)^[m + 1] u₀ x ≤ (ideOp a k F)^[m] (fun _ ↦ N) x :=
      fun m ↦ by
        rw [Function.iterate_succ_apply]
        exact ideOp_iterate_mono_on ha hδ.le hk hFm hF₂.2 hF_mono hu₁_meas
          aestronglyMeasurable_const hu₁_le m x hx
    have hlim_N' : Tendsto (fun m ↦ (ideOp a k F)^[m] (fun _ ↦ N) x) atTop (𝓝 (w x)) := by
      simpa only [hw_up_eq hx] using hlim_N x hx
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hw_lim x hx) hlim_N' hlow hhigh
  have hu_mem : ∀ n : ℕ, MemLp ((ideOp a k F)^[n] u₀) 2 (omegaMeasure a) := fun n ↦
    (memPiecewiseContinuousL2_ideOp_iterate ha hk hFm hF₂.2 hu₀ n).1
  exact ⟨w, hw_pc.1, hu_mem, hw_pc, hw_stat, hw_pos, huniq,
    tendsto_toLp_ideOp_iterate_of_tendsto ha hk hFm hF₂.2 hu_mem hw_pc.1 hu_lim⟩

end UnconditionalPersistence

end Papers.arxiv_2207_12277
