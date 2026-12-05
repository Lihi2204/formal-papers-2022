module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishant Shah, Kalpesh Bharvad, Dipsha
   Bhadrecha, Aashi Maratha, Jaita Sharma, Dhanesh Patel, "T-Controllability of Evolution
   Systems having Non-instantaneous Impulses", arXiv:2202.06267,
   https://arxiv.org/abs/2202.06267. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_06267.HeatExamples
public import TauCeti.Analysis.Semigroups.Identity

/-!
# Compiled-Source Discrepancy Counterexamples for `arXiv:2202.06267v1`

Formalizes concrete, non-vacuous counterexamples on canonical Banach spaces (`ℝ` and
`L²((0, π); ℝ)`) refuting three mathematical discrepancies in
`main.tex`:

1. **Nonlocal Lipschitz threshold `l_h = 1` (`erratum_nonlocal_lipschitz_counterexample`)**:
   Theorem 4.1 (`main.tex`, lines 265–315) asserts nonlocal trajectory controllability for any
   Lipschitz constant `0 ≤ l_h ≤ 1`, because line 306 bounds `‖h(x) - h(u)‖` by
   `l_h ‖x(τ) - u(τ)‖` instead of `l_h ‖x - u‖_∞` and line 312 divides by `1 - M l_h`. For
   `X = ℝ`, `S(t) = id` (`M = 1`), `F = G = 0`, and `h(y) = y(1)` (`l_h = 1`), every constant
   trajectory `x(τ) ≡ c` is a classical and mild solution under `W₁ = W₂ = 0`, violating
   uniqueness (`x₁(0) = 0 ≠ 1 = x₂(0)`).
2. **Local Lipschitz hypothesis without ball invariance
   (`erratum_local_lipschitz_unbounded_trajectory_counterexample`)**:
   Theorem 3.1 (`main.tex`, lines 95–105) assumes `F, G` are Lipschitz only on balls
   `B_r(X)` for `r ≤ r₀` without requiring `u` or `x` to remain inside `B_{r₀}`. For `X = ℝ`,
   `S(t) = id`, `r₀ = 1`, `F(τ, x) = 2 √(max 0 (x - 2))` (which vanishes identically on
   `B₁(0) = (-1, 1)` with `l_F(r) = 0`), and the admissible trajectory `u(τ) ≡ 2`, both
   `x₁(τ) ≡ 2` and `x₂(τ) = 2 + τ²` solve the system under `W₁ = W₂ = 0`, yet `x₂(1) = 3 ≠ 2`.
3. **Semigroup restart argument in Eq. `\eqref{nonlocal2}`
   (`erratum_nonlocal_restart_semigroup_counterexample`)**:
   Eq. `\eqref{nonlocal2}` (`main.tex`, line 257) writes `T(τ) x(t_k)` instead of
   `T(τ - t_k) x(t_k)` on `[t_k, s_k)`. For the 1D Dirichlet heat semigroup `heatSemigroup` on
   `L²((0, π); ℝ)` starting at the first normalized sine eigenmode `φ₀` (`A φ₀ = -φ₀`), the true
   mild solution at `τ = 1/2 ∈ [1/3, 2/3]` satisfies
   `x(1/2) = T(1/2 - 1/3) x(1/3) = e^{-1/2} φ₀ ≠ e^{-5/6} φ₀ = T(1/2) x(1/3)`.

## Source correspondence

* `main.tex` (`arXiv:2202.06267v1`):
  - Theorem 3.1 (lines 95–105)
  - Eq. `\eqref{nonlocal2}` (lines 254–261)
  - Theorem 4.1 (lines 265–315)
-/

public section

noncomputable section

open MeasureTheory Metric Set Topology
open scoped InnerProductSpace Real

namespace Papers.arxiv_2202_06267

open TauCeti TauCeti.PDE TauCeti.Semigroups

/-! ### Erratum 1: Failure of Nonlocal Uniqueness at `l_h = 1` -/

section Erratum1

private lemma isImpulsePartition_unit :
    IsImpulsePartition 1 0 (fun _ : ℕ ↦ (0 : ℝ)) (fun _ : ℕ ↦ (1 : ℝ)) where
  T₀_pos := zero_lt_one
  s_zero := rfl
  t_last := rfl
  s_lt_t _ _ := zero_lt_one
  t_lt_s _ hk1 hk0 := by omega

private lemma id_generator_apply_eq_zero (v : ℝ)
    (hv : v ∈ (StronglyContinuousSemigroup.id ℝ).generator.domain) :
    (StronglyContinuousSemigroup.id ℝ).generator ⟨v, hv⟩ = 0 :=
  ((LinearPMap.ext_iff.mp
    (StronglyContinuousSemigroup.id_generator_eq_zero (X := ℝ))).2).trans
    (LinearPMap.zero_apply (⟨v, trivial⟩ : (0 : ℝ →ₗ.[ℝ] ℝ).domain))

private lemma isClassicalAndMild_const_nonlocal (c : ℝ) :
    let S := StronglyContinuousSemigroup.id ℝ
    let F : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let G : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let s : ℕ → ℝ := fun _ ↦ 0
    let t : ℕ → ℝ := fun _ ↦ 1
    let h : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ := fun y ↦ y ⟨1, by norm_num⟩
    let W : ℝ → ℝ := fun _ ↦ 0
    let x : ℝ → ℝ := fun _ ↦ c
    IsImpulsiveClassicalSolutionNonlocal S F G 1 h 0 s t W W x ∧
      IsImpulsiveMildSolutionNonlocal S F G 1 h 0 s t W W x := by
  intro S F G s t h W x
  have hx_cont : ContinuousOn x (Set.Icc 0 1) := continuousOn_const
  have hhx : h (restrictIcc hx_cont) = x 0 := by simp [h, x]
  have hcl : IsImpulsiveClassicalSolutionNonlocal S F G 1 h 0 s t W W x := by
    rw [isImpulsiveClassicalSolutionNonlocal_iff]
    refine ⟨hx_cont, ?_⟩
    rw [isImpulsiveClassicalSolution_iff]
    refine ⟨inferInstance, hx_cont, hhx.symm, fun k hk ↦ ?_, fun k hk1 hk0 ↦ by omega⟩
    refine ⟨fun _ ↦ 0, continuousOn_const, fun τ _ ↦ ?_⟩
    have hdom := StronglyContinuousSemigroup.mem_id_domain (x τ)
    refine ⟨hdom, (hasDerivAt_const τ c).hasDerivWithinAt, ?_⟩
    have hgen : S.generator ⟨x τ, S.generator_domain.symm ▸ hdom⟩ = 0 :=
      id_generator_apply_eq_zero (x τ) _
    simp [hgen, F, W]
  have hW : IsPiecewiseContinuousControl 0 s t W W := by
    rw [isPiecewiseContinuousControl_iff]
    exact ⟨fun _ _ ↦ continuousOn_const, fun _ hk1 hk0 ↦ by omega⟩
  exact ⟨hcl, hcl.isImpulsiveMildSolutionNonlocal isImpulsePartition_unit continuousOn_const
    continuousOn_const hW⟩

/-- **Erratum 1 Counterexample (`main.tex`, Theorem 4.1, lines 265–315).** On `X = ℝ` with the
identity semigroup `S(t) = id` (`M = 1`), `F = G = 0`, `T₀ = 1`, `p = 0`, and `h(y) = y(1)`, the
nonlocal operator `h` is Lipschitz with constant `l_h = 1 ≤ 1`, yet both `x₁(τ) ≡ 0` and
`x₂(τ) ≡ 1` are classical and mild nonlocal solutions under `W₁ = W₂ = 0` with `x₁(0) ≠ x₂(0)`. -/
theorem erratum_nonlocal_lipschitz_counterexample :
    let S := StronglyContinuousSemigroup.id ℝ
    let F : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let G : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let s : ℕ → ℝ := fun _ ↦ 0
    let t : ℕ → ℝ := fun _ ↦ 1
    let h : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ := fun y ↦ y ⟨1, by norm_num⟩
    let W : ℝ → ℝ := fun _ ↦ 0
    let x₁ : ℝ → ℝ := fun _ ↦ 0
    let x₂ : ℝ → ℝ := fun _ ↦ 1
    IsImpulsePartition 1 0 s t ∧
      (∀ y₁ y₂ : C(Set.Icc (0 : ℝ) 1, ℝ), ‖h y₁ - h y₂‖ ≤ 1 * ‖y₁ - y₂‖) ∧
      IsImpulsiveClassicalSolutionNonlocal S F G 1 h 0 s t W W x₁ ∧
      IsImpulsiveClassicalSolutionNonlocal S F G 1 h 0 s t W W x₂ ∧
      IsImpulsiveMildSolutionNonlocal S F G 1 h 0 s t W W x₁ ∧
      IsImpulsiveMildSolutionNonlocal S F G 1 h 0 s t W W x₂ ∧
      x₁ 0 ≠ x₂ 0 := by
  intro S F G s t h W x₁ x₂
  obtain ⟨hcl₁, hmild₁⟩ := isClassicalAndMild_const_nonlocal 0
  obtain ⟨hcl₂, hmild₂⟩ := isClassicalAndMild_const_nonlocal 1
  refine ⟨isImpulsePartition_unit, fun y₁ y₂ ↦ ?_, hcl₁, hcl₂, hmild₁, hmild₂, zero_ne_one⟩
  rw [one_mul]
  simpa [h, ContinuousMap.sub_apply] using
    ContinuousMap.norm_coe_le_norm (y₁ - y₂) ⟨1, by norm_num⟩

end Erratum1

/-! ### Erratum 2: Failure of Local-Lipschitz Theorem 3.1 Outside `B_{r₀}` -/

section Erratum2

/-- **Erratum 2 Counterexample (`main.tex`, Theorem 3.1, lines 95–105).** On `X = ℝ` with
`S(t) = id`, `r₀ = 1`, `F(τ, x) = 2 √(max 0 (x - 2))`, `G = 0`, `T₀ = 1`, and `p = 0`:
1. `F` is continuous on `[0, 1] × ℝ` and vanishes identically on `Metric.ball 0 1`, so `(A2)` holds
   with `l_F(r) = 0` for all `r ≤ 1`;
2. `u(τ) ≡ 2` is an admissible trajectory (`IsAdmissibleTrajectory S 1 0 s t 2 2 u`), yet under
   `W₁ = W₂ = 0`, both `x₁(τ) ≡ 2` and `x₂(τ) = 2 + τ²` are classical and mild solutions with
   `x₂(1) = 3 ≠ 2 = u(1)`. -/
theorem erratum_local_lipschitz_unbounded_trajectory_counterexample :
    let S := StronglyContinuousSemigroup.id ℝ
    let F : ℝ → ℝ → ℝ := fun _ x ↦ 2 * Real.sqrt (max 0 (x - 2))
    let G : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let s : ℕ → ℝ := fun _ ↦ 0
    let t : ℕ → ℝ := fun _ ↦ 1
    let W : ℝ → ℝ := fun _ ↦ 0
    let u : ℝ → ℝ := fun _ ↦ 2
    let x₁ : ℝ → ℝ := fun _ ↦ 2
    let x₂ : ℝ → ℝ := fun τ ↦ 2 + τ ^ 2
    IsImpulsePartition 1 0 s t ∧
      ContinuousOn (Function.uncurry F) (Set.Icc 0 1 ×ˢ Set.univ) ∧
      (∀ r ≤ (1 : ℝ), ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ y₁ ∈ Metric.ball (0 : ℝ) r,
        ∀ y₂ ∈ Metric.ball (0 : ℝ) r, ‖F τ y₁ - F τ y₂‖ ≤ 0 * ‖y₁ - y₂‖) ∧
      IsAdmissibleTrajectory S 1 0 s t 2 2 u ∧
      IsPiecewiseContinuousControl 0 s t W W ∧
      IsImpulsiveClassicalSolution S F G 1 0 s t W W 2 x₁ ∧
      IsImpulsiveMildSolution S F G 1 0 s t W W 2 x₁ ∧
      IsImpulsiveClassicalSolution S F G 1 0 s t W W 2 x₂ ∧
      IsImpulsiveMildSolution S F G 1 0 s t W W 2 x₂ ∧
      x₂ 1 ≠ u 1 := by
  intro S F G s t W u x₁ x₂
  have hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc 0 1 ×ˢ Set.univ) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ 2 * Real.sqrt (max 0 (p.2 - 2))) := by
      fun_prop
    exact hcont.continuousOn
  have hF_ball : ∀ r ≤ (1 : ℝ), ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ y₁ ∈ Metric.ball (0 : ℝ) r,
      ∀ y₂ ∈ Metric.ball (0 : ℝ) r, ‖F τ y₁ - F τ y₂‖ ≤ 0 * ‖y₁ - y₂‖ := by
    intro r hr τ _ y₁ hy₁ y₂ hy₂
    have hy₁_lt : y₁ < 1 := by
      have h1 : |y₁| < r := by simpa [Metric.mem_ball, dist_zero_right] using hy₁
      linarith [(abs_lt.mp h1).2]
    have hy₂_lt : y₂ < 1 := by
      have h2 : |y₂| < r := by simpa [Metric.mem_ball, dist_zero_right] using hy₂
      linarith [(abs_lt.mp h2).2]
    have hFy₁ : F τ y₁ = 0 := by
      simp [F, max_eq_left (by linarith : y₁ - 2 ≤ 0)]
    have hFy₂ : F τ y₂ = 0 := by
      simp [F, max_eq_left (by linarith : y₂ - 2 ≤ 0)]
    simp [hFy₁, hFy₂]
  have hu_adm : IsAdmissibleTrajectory S 1 0 s t 2 2 u := by
    refine isAdmissibleTrajectory_of_hasDerivWithinAt_Icc S isImpulsePartition_unit
      (u' := fun _ ↦ 0) (Au := fun _ ↦ 0) continuousOn_const rfl rfl
      continuousOn_const continuousOn_const fun τ _ ↦ ?_
    refine ⟨StronglyContinuousSemigroup.mem_id_domain (u τ),
      (hasDerivAt_const τ (2 : ℝ)).hasDerivWithinAt, ?_⟩
    exact (id_generator_apply_eq_zero (u τ) _).symm
  have hW : IsPiecewiseContinuousControl 0 s t W W := by
    rw [isPiecewiseContinuousControl_iff]
    exact ⟨fun _ _ ↦ continuousOn_const, fun _ hk1 hk0 ↦ by omega⟩
  have hx₁_cl : IsImpulsiveClassicalSolution S F G 1 0 s t W W 2 x₁ := by
    rw [isImpulsiveClassicalSolution_iff]
    refine ⟨inferInstance, continuousOn_const, rfl, fun k hk ↦ ?_, fun k hk1 hk0 ↦ by omega⟩
    refine ⟨fun _ ↦ 0, continuousOn_const, fun τ _ ↦ ?_⟩
    have hdom := StronglyContinuousSemigroup.mem_id_domain (x₁ τ)
    refine ⟨hdom, (hasDerivAt_const τ (2 : ℝ)).hasDerivWithinAt, ?_⟩
    have hgen : S.generator ⟨x₁ τ, S.generator_domain.symm ▸ hdom⟩ = 0 :=
      id_generator_apply_eq_zero (x₁ τ) _
    simp [hgen, F, x₁, W]
  have hx₂_cont : ContinuousOn x₂ (Set.Icc 0 1) := by
    have hcont : Continuous x₂ := by fun_prop
    exact hcont.continuousOn
  have hx₂_cl : IsImpulsiveClassicalSolution S F G 1 0 s t W W 2 x₂ := by
    rw [isImpulsiveClassicalSolution_iff]
    refine ⟨inferInstance, hx₂_cont, by simp [x₂], fun k hk ↦ ?_, fun k hk1 hk0 ↦ by omega⟩
    refine ⟨fun τ ↦ 2 * τ, (continuous_const.mul continuous_id).continuousOn, fun τ hτ ↦ ?_⟩
    have hd : HasDerivAt x₂ (2 * τ) τ := by
      have h1 := ((hasDerivAt_const τ (2 : ℝ)).add (hasDerivAt_pow 2 τ))
      convert h1 using 1
      ring
    have hF_val : F τ (x₂ τ) = 2 * τ := by
      dsimp only [F, x₂]
      have hsub : 2 + τ ^ 2 - 2 = τ ^ 2 := by ring
      rw [hsub, max_eq_right (sq_nonneg τ), Real.sqrt_sq hτ.1]
    have hdom := StronglyContinuousSemigroup.mem_id_domain (x₂ τ)
    have hgen : S.generator ⟨x₂ τ, S.generator_domain.symm ▸ hdom⟩ = 0 :=
      id_generator_apply_eq_zero (x₂ τ) _
    refine ⟨hdom, hd.hasDerivWithinAt, ?_⟩
    rw [hgen, hF_val]
    simp [W]
  exact ⟨isImpulsePartition_unit, hF_cont, hF_ball, hu_adm, hW,
    hx₁_cl, hx₁_cl.isImpulsiveMildSolution isImpulsePartition_unit hF_cont continuousOn_const hW,
    hx₂_cl, hx₂_cl.isImpulsiveMildSolution isImpulsePartition_unit hF_cont continuousOn_const hW,
    by norm_num [x₂, u]⟩

end Erratum2

/-! ### Erratum 3: Semigroup Restart Argument in Eq. `\eqref{nonlocal2}` -/

section Erratum3

/-- **Erratum 3 Counterexample (`main.tex`, Eq. `\eqref{nonlocal2}`, line 257).** On
`HeatState = L²((0, π); ℝ)` with `heatSemigroup` generated by `∂²_ψ`, `F = G = 0`, `W₁ = W₂ = 0`,
`T₀ = 1`, `p = 1`, and switching partition `0 = s₀ < t₁ = 1/3 < s₁ = 2/3 < t₂ = 1`, let `φ₀` be
the first normalized Dirichlet sine eigenmode (`A φ₀ = -φ₀`, `‖φ₀‖ = 1`) and `x(τ) = T(τ) φ₀`.
Then `x` is a mild solution on `[0, 1]` starting at `x(0) = φ₀`, and at `τ = 1/2 ∈ [1/3, 2/3]`
the true mild solution satisfies `x(1/2) = T(1/2 - 1/3) x(1/3) = e^{-1/2} φ₀`, whereas the
unshifted formula `T(1/2) x(1/3)` printed in Eq. `\eqref{nonlocal2}` evaluates to `e^{-5/6} φ₀`. -/
theorem erratum_nonlocal_restart_semigroup_counterexample :
    ∃ (φ₀ : HeatState) (x : ℝ → HeatState),
      let F : ℝ → HeatState → HeatState := fun _ _ ↦ 0
      let G : ℝ → HeatState → HeatState := fun _ _ ↦ 0
      let W : ℝ → HeatState := fun _ ↦ 0
      φ₀ ≠ 0 ∧
        (∀ t : ℝ, 0 ≤ t → heatSemigroup.realOperator t φ₀ = Real.exp (-t) • φ₀) ∧
        IsImpulsiveMildSolution heatSemigroup F G 1 1 heatPartition_s heatPartition_t W W φ₀ x ∧
        IsImpulsiveMildSolutionNonlocal heatSemigroup F G 1 (fun _ ↦ φ₀) 1
          heatPartition_s heatPartition_t W W x ∧
        (1 / 2 : ℝ) ∈ Set.Icc (heatPartition_t 1) (heatPartition_s 1) ∧
        x (1 / 2) = heatSemigroup.realOperator (1 / 2 - heatPartition_t 1)
          (x (heatPartition_t 1)) ∧
        x (1 / 2) ≠ heatSemigroup.realOperator (1 / 2) (x (heatPartition_t 1)) := by
  obtain ⟨basis, u, hu_val, hu_eig⟩ := exists_heatSineBasis
  let φ₀ : HeatState := basis 0
  let x : ℝ → HeatState := fun τ ↦ heatSemigroup.realOperator τ φ₀
  have hφ₀_ne : φ₀ ≠ 0 := by
    intro h0
    have hnorm := basis.orthonormal.1 0
    rw [show basis 0 = φ₀ from rfl, h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have haction : ∀ t : ℝ, 0 ≤ t → heatSemigroup.realOperator t φ₀ = Real.exp (-t) • φ₀ := by
    intro t ht
    rw [heatSemigroup_realOperator_eq_tsum basis u hu_val hu_eig ht φ₀]
    have hsum : HasSum (fun k : ℕ ↦ Real.exp (-t * ((k + 1 : ℝ)) ^ 2) • ⟪basis k, φ₀⟫_ℝ • basis k)
        (Real.exp (-t) • φ₀) := by
      convert hasSum_single 0 (fun k (hk : k ≠ 0) ↦ ?_) using 1
      · simp [φ₀, basis.orthonormal.1 0]
      · have horth : ⟪basis k, basis 0⟫_ℝ = 0 := basis.orthonormal.2 hk
        simp [φ₀, horth]
    exact hsum.tsum_eq
  have hx_cont : ContinuousOn x (Set.Icc 0 1) :=
    heatSemigroup.continuousOn_realOperator_apply continuousOn_id continuousOn_const
  have hx_mild : IsImpulsiveMildSolution heatSemigroup (fun _ _ ↦ 0) (fun _ _ ↦ 0) 1 1
      heatPartition_s heatPartition_t (fun _ ↦ 0) (fun _ ↦ 0) φ₀ x := by
    rw [isImpulsiveMildSolution_iff]
    refine ⟨inferInstance, hx_cont, heatSemigroup.realOperator_zero_apply φ₀,
      fun k hk τ hτ ↦ ?_, fun k hk1 hk1' τ hτ ↦ ?_⟩
    · have hsk_nn : 0 ≤ heatPartition_s k := by
        interval_cases k
        · simp
        · simp; norm_num
      have hadd := heatSemigroup.realOperator_add_apply (τ - heatPartition_s k)
        (heatPartition_s k) (sub_nonneg.mpr hτ.1) hsk_nn
      rw [sub_add_cancel] at hadd
      dsimp only [x]
      rw [← hadd]
      simp
    · have htk_nn : 0 ≤ heatPartition_t k := by
        interval_cases k; simp
      have hadd := heatSemigroup.realOperator_add_apply (τ - heatPartition_t k)
        (heatPartition_t k) (sub_nonneg.mpr hτ.1) htk_nn
      rw [sub_add_cancel] at hadd
      dsimp only [x]
      rw [← hadd]
      simp
  refine ⟨φ₀, x, hφ₀_ne, haction, hx_mild,
    (isImpulsiveMildSolutionNonlocal_iff _ _ _ _ _ _ _ _ _ _ _).mpr ⟨hx_cont, hx_mild⟩,
    ⟨by simp; norm_num, by simp; norm_num⟩, ?_, ?_⟩
  · have ht1 : heatPartition_t 1 = 1 / 3 := by simp
    rw [ht1]
    have hadd := heatSemigroup.realOperator_add_apply (1 / 2 - 1 / 3) (1 / 3)
      (by norm_num) (by norm_num)
    rw [sub_add_cancel] at hadd
    dsimp only [x]
    exact hadd φ₀
  · have htrue : x (1 / 2) = Real.exp (-(1 / 2 : ℝ)) • φ₀ :=
      haction (1 / 2) (by norm_num)
    have herr : heatSemigroup.realOperator (1 / 2) (x (heatPartition_t 1)) =
        Real.exp (-(5 / 6 : ℝ)) • φ₀ := by
      have ht1 : heatPartition_t 1 = (1 / 3 : ℝ) := by simp
      rw [ht1]
      dsimp only [x]
      rw [haction (1 / 3) (by norm_num), map_smul, haction (1 / 2) (by norm_num), smul_smul,
        ← Real.exp_add]
      congr 2
      norm_num
    rw [htrue, herr]
    intro heq
    have hcoeff : Real.exp (-(1 / 2 : ℝ)) = Real.exp (-(5 / 6 : ℝ)) :=
      smul_left_injective ℝ hφ₀_ne heq
    have harg := Real.exp_injective hcoeff
    norm_num at harg

end Erratum3

end Papers.arxiv_2202_06267
