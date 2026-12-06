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

Formalizes concrete, non-vacuous counterexamples and disproofs on canonical Banach spaces (`ℝ` and
`L²((0, π); ℝ)`) refuting three mathematical discrepancies in `main.tex`:

1. **Nonlocal Lipschitz threshold `l_h = 1` (`erratum_nonlocal_lipschitz_counterexample`,
   `erratum_nonlocal_lipschitz_disproof`, `erratum_nonlocal_ball_exit_counterexample`)**:
   Theorem 4.1 (`main.tex:265–315`) asserts nonlocal trajectory controllability for any
   Lipschitz constant `0 ≤ l_h ≤ 1`, because `main.tex:306` bounds `‖h(x) - h(u)‖` by
   `l_h ‖x(τ) - u(τ)‖` instead of `l_h ‖x - u‖_∞` and `main.tex:312` divides by `1 - M l_h`. For
   `X = ℝ`, `S(t) = id` (`M = 1`), `F = G = 0`, and `h(y) = y(1)` or `h(y) = y(0)` (`l_h = 1`),
   every constant trajectory `x(τ) ≡ c` is a classical and mild solution under `W₁ = W₂ = 0`,
   refuting `IsTrajectoryControllableNonlocal` across all controls. Moreover, under local
   Lipschitz `(A2)–(A3)` on `B₁(0)` and `h(y) = (1/2) y(1)` (`l_h = 1/2 < 1`), an alternative
   nonlocal solution can exit `B₁(0)`, showing why the ball-restricted Theorem 4.1 restricts both
   `u` and `x` to `Metric.ball 0 r₀`.
2. **Local Lipschitz hypothesis without ball invariance
   (`erratum_local_lipschitz_unbounded_trajectory_counterexample`,
   `erratum_local_lipschitz_disproof`)**:
   Theorem 3.1 (`main.tex:95–105`) assumes `F, G` are Lipschitz only on balls `B_r(X)` for
   `r ≤ r₀` without requiring `u` or `x` to remain inside `B_{r₀}`. For `X = ℝ`, `S(t) = id`,
   `r₀ = 1`, `F(τ, x) = 2 √(max 0 (x - 2))` (vanishing on `B₁(0) = (-1, 1)` with `l_F(r) = 0`),
   and `u(τ) ≡ 2`, both `x₁(τ) ≡ 2` and `x₂(τ) = 2 + τ²` solve the system under `W₁ = W₂ = 0`,
   refuting `IsTrajectoryControllable` across all controls.
3. **Semigroup restart argument in Eq. (4.2)
   (`erratum_nonlocal_restart_semigroup_counterexample`)**:
   Eq. (4.2) (`main.tex:257`) writes `T(τ) x(t_k)` instead of `T(τ - t_k) x(t_k)` on `[t_k, s_k)`.
   For the 1D Dirichlet heat semigroup `heatSemigroup` on `L²((0, π); ℝ)` starting at the first
   normalized sine eigenmode `φ₀` (`A φ₀ = -φ₀`), the true mild solution at `τ = 1/2 ∈ [1/3, 2/3]`
   satisfies `x(1/2) = T(1/2 - 1/3) x(1/3) = e^{-1/2} φ₀ ≠ e^{-5/6} φ₀ = T(1/2) x(1/3)`.

## Source correspondence

* `main.tex` (`arXiv:2202.06267v1`):
  - Theorem 3.1 (`main.tex:95–105`)
  - Eq. (4.2) (`main.tex:254–261`)
  - Theorem 4.1 (`main.tex:265–315`)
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
    let h : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ := fun y ↦ y ⟨1, by norm_num⟩
    IsImpulsiveClassicalSolutionNonlocal (StronglyContinuousSemigroup.id ℝ)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) 1 h 0 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ c) ∧
    IsImpulsiveMildSolutionNonlocal (StronglyContinuousSemigroup.id ℝ)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) 1 h 0 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ c) := by
  intro h
  have hx_cont : ContinuousOn (fun _ : ℝ ↦ c) (Set.Icc 0 1) := continuousOn_const
  have hhx : h (restrictIcc hx_cont) = c := by simp [h]
  have hcl : IsImpulsiveClassicalSolutionNonlocal (StronglyContinuousSemigroup.id ℝ)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) 1 h 0 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ c) := by
    rw [isImpulsiveClassicalSolutionNonlocal_iff]
    refine ⟨hx_cont, ?_⟩
    rw [isImpulsiveClassicalSolution_iff]
    refine ⟨inferInstance, hx_cont, hhx.symm, fun k hk ↦ ?_, fun k hk1 hk0 ↦ by omega⟩
    refine ⟨fun _ ↦ 0, continuousOn_const, fun τ _ ↦ ?_⟩
    have hdom := StronglyContinuousSemigroup.mem_id_domain c
    refine ⟨hdom, (hasDerivAt_const τ c).hasDerivWithinAt, ?_⟩
    have hgen : (StronglyContinuousSemigroup.id ℝ).generator
        ⟨c, (StronglyContinuousSemigroup.id ℝ).generator_domain.symm ▸ hdom⟩ = 0 :=
      id_generator_apply_eq_zero c _
    simp [hgen]
  have hW : IsPiecewiseContinuousControl 0 (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))
      (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ)) := by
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

/-! ### Erratum 3: Semigroup Restart Argument in Eq. (4.2) -/

section Erratum3

/-- **Erratum 3 Counterexample (`main.tex`, Eq. (4.2), line 257).** On
`HeatState = L²((0, π); ℝ)` with `heatSemigroup` generated by `∂²_ψ`, `F = G = 0`, `W₁ = W₂ = 0`,
`T₀ = 1`, `p = 1`, and switching partition `0 = s₀ < t₁ = 1/3 < s₁ = 2/3 < t₂ = 1`, let `φ₀` be
the first normalized Dirichlet sine eigenmode (`A φ₀ = -φ₀`, `‖φ₀‖ = 1`) and `x(τ) = T(τ) φ₀`.
Then `x` is a mild solution on `[0, 1]` starting at `x(0) = φ₀`, and at `τ = 1/2 ∈ [1/3, 2/3]`
the true mild solution satisfies `x(1/2) = T(1/2 - 1/3) x(1/3) = e^{-1/2} φ₀`, whereas the
unshifted formula `T(1/2) x(1/3)` printed in Eq. (4.2) evaluates to `e^{-5/6} φ₀`. -/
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

/-! ### Full Controllability Disproofs Across All Controls -/

section FullDisproofs

private lemma eq_zero_on_Icc_of_integral_eq_zero {W : ℝ → ℝ}
    (hW_cont : ContinuousOn W (Set.Icc 0 1))
    (hint_zero : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∫ ζ in (0 : ℝ)..τ, W ζ = 0) :
    ∀ τ ∈ Set.Icc (0 : ℝ) 1, W τ = 0 := by
  intro τ hτ
  by_contra hne
  have hpos_abs : 0 < |W τ| / 2 := by positivity
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hW_cont τ hτ) (Metric.ball_mem_nhds (W τ) hpos_abs))
  let a : ℝ := max 0 (τ - δ / 2)
  let b : ℝ := min 1 (τ + δ / 2)
  have hab : a < b := by
    dsimp only [a, b]
    rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
    · simp only [zero_sub, zero_add]
      rw [max_eq_left (by linarith)]
      exact lt_min zero_lt_one (by linarith)
    · rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨zero_lt_one, by linarith [hτ.1]⟩, ⟨by linarith [hτ.2], by linarith⟩⟩
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, (hab.le.trans (min_le_left _ _))⟩
  have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := ⟨(le_max_left _ _).trans hab.le, min_le_left _ _⟩
  have hsub_ab : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc ha_mem.1 hb_mem.2
  have hInt_a : IntervalIntegrable W volume 0 a :=
    (hW_cont.mono (by
      rw [Set.uIcc_of_le ha_mem.1]
      exact Set.Icc_subset_Icc_right ha_mem.2)).intervalIntegrable
  have hInt_b : IntervalIntegrable W volume 0 b :=
    (hW_cont.mono (by
      rw [Set.uIcc_of_le hb_mem.1]
      exact Set.Icc_subset_Icc_right hb_mem.2)).intervalIntegrable
  have hInt_ab : IntervalIntegrable W volume a b :=
    (hW_cont.mono (by rw [Set.uIcc_of_le hab.le]; exact hsub_ab)).intervalIntegrable
  have hint_ab_zero : ∫ ζ in a..b, W ζ = 0 := by
    rw [← intervalIntegral.integral_interval_sub_left hInt_b hInt_a,
      hint_zero b hb_mem, hint_zero a ha_mem, sub_zero]
  have hball_sub : ∀ ζ ∈ Set.Icc a b, |W ζ - W τ| < |W τ| / 2 := fun ζ hζ ↦ by
    have hdist : dist ζ τ < δ := by
      rw [Real.dist_eq, abs_lt]
      have ha_ge : τ - δ / 2 ≤ ζ := (le_max_right _ _).trans hζ.1
      have hb_le : ζ ≤ τ + δ / 2 := hζ.2.trans (min_le_right _ _)
      constructor <;> linarith
    simpa [Metric.mem_ball, Real.dist_eq] using hδ_sub ⟨hdist, hsub_ab hζ⟩
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hbound : ∀ ζ ∈ Set.Icc a b, W ζ ≤ W τ / 2 := fun ζ hζ ↦ by
      have h1 := (abs_lt.mp (hball_sub ζ hζ)).2
      rw [abs_of_neg hneg] at h1
      linarith
    have hmono := intervalIntegral.integral_mono_on hab.le hInt_ab intervalIntegrable_const hbound
    rw [intervalIntegral.integral_const, smul_eq_mul, hint_ab_zero] at hmono
    nlinarith [sub_pos.mpr hab]
  · have hbound : ∀ ζ ∈ Set.Icc a b, W τ / 2 ≤ W ζ := fun ζ hζ ↦ by
      have h1 := (abs_lt.mp (hball_sub ζ hζ)).1
      rw [abs_of_pos hpos] at h1
      linarith
    have hmono := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hInt_ab hbound
    rw [intervalIntegral.integral_const, smul_eq_mul, hint_ab_zero] at hmono
    nlinarith [sub_pos.mpr hab]

private lemma id_realOperator_eq_self {t : ℝ} (_ht : 0 ≤ t) (v : ℝ) :
    (StronglyContinuousSemigroup.id ℝ).realOperator t v = v := by
  rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.id_apply_apply]

private lemma id_zero_mild_of_W_eq_zero {F G : ℝ → ℝ → ℝ}
    {s t : ℕ → ℝ} {W₁ W₂ x : ℝ → ℝ}
    (hF_eq : ∀ ζ ∈ Set.Icc (0 : ℝ) 1, F ζ (x ζ) = 0)
    (hW₁_zero : ∀ ζ ∈ Set.Icc (0 : ℝ) 1, W₁ ζ = 0)
    (hx_const : ∀ τ ∈ Set.Icc (0 : ℝ) 1, x τ = x 0)
    (hx_cont : ContinuousOn x (Set.Icc 0 1))
    (hs_t : s 0 = 0 ∧ t 1 = 1) :
    IsImpulsiveMildSolution (StronglyContinuousSemigroup.id ℝ) F G 1 0 s t W₁ W₂ (x 0) x := by
  rw [isImpulsiveMildSolution_iff]
  refine ⟨inferInstance, hx_cont, rfl, fun k hk τ hτ ↦ ?_, fun k hk1 hk0 ↦ by omega⟩
  have hk0 : k = 0 := by omega
  subst hk0
  rw [hs_t.1, hs_t.2] at hτ
  rw [hs_t.1]
  have hint : ∫ ζ in (0 : ℝ)..τ, (StronglyContinuousSemigroup.id ℝ).realOperator (τ - ζ)
      (F ζ (x ζ) + W₁ ζ) = 0 := by
    calc ∫ ζ in (0 : ℝ)..τ, (StronglyContinuousSemigroup.id ℝ).realOperator (τ - ζ)
            (F ζ (x ζ) + W₁ ζ)
        = ∫ _ζ in (0 : ℝ)..τ, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
          rw [Set.uIcc_of_le hτ.1] at hζ
          have hζ01 : ζ ∈ Set.Icc (0 : ℝ) 1 := ⟨hζ.1, hζ.2.trans hτ.2⟩
          simp [hF_eq ζ hζ01, hW₁_zero ζ hζ01]
      _ = 0 := intervalIntegral.integral_zero
  rw [hint, add_zero, id_realOperator_eq_self (sub_nonneg.mpr hτ.1)]
  exact hx_const τ hτ

private lemma unitId_not_trajControllableNonlocal
    (h : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ)
    (hh0 : h (restrictIcc (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 0 1))) =
      0)
    (hh1 : h (restrictIcc (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc 0 1))) =
      1) :
    ¬ IsTrajectoryControllableNonlocal (StronglyContinuousSemigroup.id ℝ)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) 1 h 0 (fun _ ↦ 0) (fun _ ↦ 1) := by
  intro hctrl
  let S := StronglyContinuousSemigroup.id ℝ
  let s : ℕ → ℝ := fun _ ↦ 0
  let t : ℕ → ℝ := fun _ ↦ 1
  let u : ℝ → ℝ := fun _ ↦ 0
  have hu_adm : IsAdmissibleTrajectoryNonlocal S 1 h 0 s t 0 u := by
    rw [isAdmissibleTrajectoryNonlocal_iff]
    refine ⟨continuousOn_const, isAdmissibleTrajectory_of_hasDerivWithinAt_Icc S
      isImpulsePartition_unit (u' := fun _ ↦ 0) (Au := fun _ ↦ 0) continuousOn_const
      (by simpa [u] using hh0.symm) rfl continuousOn_const continuousOn_const fun τ _ ↦ ?_⟩
    exact ⟨StronglyContinuousSemigroup.mem_id_domain 0,
      (hasDerivAt_const τ (0 : ℝ)).hasDerivWithinAt,
      (id_generator_apply_eq_zero 0 _).symm⟩
  rw [isTrajectoryControllableNonlocal_iff] at hctrl
  obtain ⟨W₁, W₂, hW, hu_mild, huniq⟩ := hctrl 0 u hu_adm
  have hW₁_zero : ∀ τ ∈ Set.Icc (0 : ℝ) 1, W₁ τ = 0 := by
    refine eq_zero_on_Icc_of_integral_eq_zero
      (((isPiecewiseContinuousControl_iff _ _ _ _ _).mp hW).1 0 le_rfl) fun τ hτ ↦ ?_
    obtain ⟨_, hu_m⟩ := (isImpulsiveMildSolutionNonlocal_iff _ _ _ _ _ _ _ _ _ _ _).mp hu_mild
    have hduh := ((isImpulsiveMildSolution_iff _ _ _ _ _ _ _ _ _ _ _).mp hu_m).2.2.2.1
      0 (by omega) τ (by simpa [s, t] using hτ)
    have hint_eq : ∫ ζ in (0 : ℝ)..τ, S.realOperator (τ - ζ) (W₁ ζ) =
        ∫ ζ in (0 : ℝ)..τ, W₁ ζ := by
      refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
      rw [Set.uIcc_of_le hτ.1] at hζ
      exact id_realOperator_eq_self (sub_nonneg.mpr hζ.2) _
    simpa [S, s, u, hint_eq] using hduh.symm
  let x : ℝ → ℝ := fun _ ↦ 1
  have hx_mild : IsImpulsiveMildSolutionNonlocal S (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      1 h 0 s t W₁ W₂ x := by
    rw [isImpulsiveMildSolutionNonlocal_iff]
    refine ⟨continuousOn_const, ?_⟩
    have hx0 : h (restrictIcc (continuousOn_const : ContinuousOn x (Set.Icc 0 1))) = x 0 := hh1
    rw [hx0]
    exact id_zero_mild_of_W_eq_zero (fun _ _ ↦ rfl) hW₁_zero (fun _ _ ↦ rfl)
      continuousOn_const ⟨rfl, rfl⟩
  have heq := huniq x hx_mild 1 ⟨zero_le_one, le_rfl⟩
  norm_num [x, u] at heq

/-- **Full Disproof of Literal Theorem 4.1 (`main.tex:265–315`) Across All Controls.** For
`X = ℝ`, `S(t) = id` (`M = 1`), `F = G = 0`, `T₀ = 1`, `p = 0`, neither `h₁(y) = y(1)` nor the
pointwise operator `h₀(y) = y(0)` (`g = id : ℝ → ℝ`, matching `main.tex:273`) is trajectory
controllable (`¬ IsTrajectoryControllableNonlocal`), even though both satisfy `(A1)–(A4)` with
`l_h = 1 ≤ 1`. -/
theorem erratum_nonlocal_lipschitz_disproof :
    let h₁ : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ := fun y ↦ y ⟨1, zero_le_one, le_rfl⟩
    let h₀ : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ := fun y ↦ y ⟨0, le_rfl, zero_le_one⟩
    IsImpulsePartition 1 0 (fun _ ↦ 0) (fun _ ↦ 1) ∧
      (∀ y₁ y₂ : C(Set.Icc (0 : ℝ) 1, ℝ), ‖h₁ y₁ - h₁ y₂‖ ≤ 1 * ‖y₁ - y₂‖) ∧
      (∀ y₁ y₂ : C(Set.Icc (0 : ℝ) 1, ℝ), ‖h₀ y₁ - h₀ y₂‖ ≤ 1 * ‖y₁ - y₂‖) ∧
      ¬ IsTrajectoryControllableNonlocal (StronglyContinuousSemigroup.id ℝ)
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) 1 h₁ 0 (fun _ ↦ 0) (fun _ ↦ 1) ∧
      ¬ IsTrajectoryControllableNonlocal (StronglyContinuousSemigroup.id ℝ)
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) 1 h₀ 0 (fun _ ↦ 0) (fun _ ↦ 1) := by
  intro h₁ h₀
  refine ⟨isImpulsePartition_unit, fun y₁ y₂ ↦ ?_, fun y₁ y₂ ↦ ?_,
    unitId_not_trajControllableNonlocal h₁ (by simp [h₁]) (by simp [h₁]),
    unitId_not_trajControllableNonlocal h₀ (by simp [h₀]) (by simp [h₀])⟩
  · rw [one_mul]
    simpa [h₁, ContinuousMap.sub_apply] using
      ContinuousMap.norm_coe_le_norm (y₁ - y₂) ⟨1, zero_le_one, le_rfl⟩
  · rw [one_mul]
    simpa [h₀, ContinuousMap.sub_apply] using
      ContinuousMap.norm_coe_le_norm (y₁ - y₂) ⟨0, le_rfl, zero_le_one⟩

/-- **Necessity of Ball Restriction on Candidate Solutions in Local-Lipschitz Theorem 4.1.**
On `X = ℝ` with `S(t) = id` (`M = 1`), `r₀ = 1`, `F(τ, y) = max 0 (min 2 (2 * (y - 1)))`,
`G = 0`, `T₀ = 1`, `p = 0`, and `h(y) = (1 / 2) * y(1)` (`l_h = 1 / 2`), the contraction condition
`1 ^ 1 * exp(1 * 0 * 1) * (1 / 2) = 1 / 2 < 1` holds and `u(τ) ≡ 0` stays inside
`Metric.ball 0 1`, yet `x(τ) = 2 + 2 * τ` is a classical and mild nonlocal solution under the same
feedback control `W₁ = W₂ = 0` that leaves `Metric.ball 0 1` with `x(1) = 4 ≠ 0 = u(1)`. -/
theorem erratum_nonlocal_ball_exit_counterexample :
    let S := StronglyContinuousSemigroup.id ℝ
    let F : ℝ → ℝ → ℝ := fun _ y ↦ max 0 (min 2 (2 * (y - 1)))
    let G : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let s : ℕ → ℝ := fun _ ↦ 0
    let t : ℕ → ℝ := fun _ ↦ 1
    let h : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ := fun y ↦ (1 / 2 : ℝ) * y ⟨1, zero_le_one, le_rfl⟩
    let W : ℝ → ℝ := fun _ ↦ 0
    let u : ℝ → ℝ := fun _ ↦ 0
    let x : ℝ → ℝ := fun τ ↦ 2 + 2 * τ
    IsImpulsePartition 1 0 s t ∧
      ContinuousOn (Function.uncurry F) (Set.Icc 0 1 ×ˢ Set.univ) ∧
      (∀ r ≤ (1 : ℝ), ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ y₁ ∈ Metric.ball (0 : ℝ) r,
        ∀ y₂ ∈ Metric.ball (0 : ℝ) r, ‖F τ y₁ - F τ y₂‖ ≤ 0 * ‖y₁ - y₂‖) ∧
      (∀ y₁ y₂ : C(Set.Icc (0 : ℝ) 1, ℝ), ‖h y₁ - h y₂‖ ≤ (1 / 2 : ℝ) * ‖y₁ - y₂‖) ∧
      IsAdmissibleTrajectoryNonlocal S 1 h 0 s t 0 u ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖u τ‖ < 1) ∧
      IsImpulsiveMildSolutionNonlocal S F G 1 h 0 s t W W u ∧
      IsImpulsiveClassicalSolutionNonlocal S F G 1 h 0 s t W W x ∧
      IsImpulsiveMildSolutionNonlocal S F G 1 h 0 s t W W x ∧
      x 1 ≠ u 1 := by
  intro S F G s t h W u x
  have hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc 0 1 ×ˢ Set.univ) := by
    have hc : Continuous (fun p : ℝ × ℝ ↦ max 0 (min 2 (2 * (p.2 - 1)))) := by fun_prop
    exact hc.continuousOn
  have hF_ball : ∀ r ≤ (1 : ℝ), ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ y₁ ∈ Metric.ball (0 : ℝ) r,
      ∀ y₂ ∈ Metric.ball (0 : ℝ) r, ‖F τ y₁ - F τ y₂‖ ≤ 0 * ‖y₁ - y₂‖ := by
    intro r hr τ _ y₁ hy₁ y₂ hy₂
    have hy₁_lt : y₁ < 1 := by
      have h1 : |y₁| < r := by simpa [Metric.mem_ball, dist_zero_right] using hy₁
      linarith [(abs_lt.mp h1).2]
    have hy₂_lt : y₂ < 1 := by
      have h2 : |y₂| < r := by simpa [Metric.mem_ball, dist_zero_right] using hy₂
      linarith [(abs_lt.mp h2).2]
    have hFy₁ : F τ y₁ = 0 := by simp [F, min_eq_right (by linarith : 2 * (y₁ - 1) ≤ 2),
      max_eq_left (by linarith : 2 * (y₁ - 1) ≤ 0)]
    have hFy₂ : F τ y₂ = 0 := by simp [F, min_eq_right (by linarith : 2 * (y₂ - 1) ≤ 2),
      max_eq_left (by linarith : 2 * (y₂ - 1) ≤ 0)]
    simp [hFy₁, hFy₂]
  have hh_lip : ∀ y₁ y₂ : C(Set.Icc (0 : ℝ) 1, ℝ), ‖h y₁ - h y₂‖ ≤ (1 / 2 : ℝ) * ‖y₁ - y₂‖ := by
    intro y₁ y₂
    have hdiff : h y₁ - h y₂ = (1 / 2 : ℝ) * (y₁ - y₂) ⟨1, zero_le_one, le_rfl⟩ := by
      simp [h, ContinuousMap.sub_apply]; ring
    rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left
      (ContinuousMap.norm_coe_le_norm (y₁ - y₂) ⟨1, zero_le_one, le_rfl⟩) (by norm_num)
  have hu_adm : IsAdmissibleTrajectoryNonlocal S 1 h 0 s t 0 u := by
    rw [isAdmissibleTrajectoryNonlocal_iff]
    refine ⟨continuousOn_const, isAdmissibleTrajectory_of_hasDerivWithinAt_Icc S
      isImpulsePartition_unit (u' := fun _ ↦ 0) (Au := fun _ ↦ 0) continuousOn_const
      (by simp [h, u]) rfl continuousOn_const continuousOn_const fun τ _ ↦ ?_⟩
    exact ⟨StronglyContinuousSemigroup.mem_id_domain 0,
      (hasDerivAt_const τ (0 : ℝ)).hasDerivWithinAt,
      (id_generator_apply_eq_zero 0 _).symm⟩
  have hW : IsPiecewiseContinuousControl 0 s t W W := by
    rw [isPiecewiseContinuousControl_iff]
    exact ⟨fun _ _ ↦ continuousOn_const, fun _ hk1 hk0 ↦ by omega⟩
  have hu_mild : IsImpulsiveMildSolutionNonlocal S F G 1 h 0 s t W W u := by
    rw [isImpulsiveMildSolutionNonlocal_iff]
    refine ⟨continuousOn_const, ?_⟩
    have hu0 : h (restrictIcc (continuousOn_const : ContinuousOn u (Set.Icc 0 1))) = u 0 := by
      simp [h, u]
    rw [hu0]
    exact id_zero_mild_of_W_eq_zero (fun _ _ ↦ by simp [F, u]) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) continuousOn_const ⟨rfl, rfl⟩
  have hx_cont : ContinuousOn x (Set.Icc 0 1) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  have hx_cl : IsImpulsiveClassicalSolutionNonlocal S F G 1 h 0 s t W W x := by
    rw [isImpulsiveClassicalSolutionNonlocal_iff]
    refine ⟨hx_cont, ?_⟩
    have hx0 : h (restrictIcc hx_cont) = x 0 := by
      simp [h, x]
      norm_num
    rw [isImpulsiveClassicalSolution_iff]
    refine ⟨inferInstance, hx_cont, hx0.symm, fun k hk ↦ ?_, fun k hk1 hk0 ↦ by omega⟩
    refine ⟨fun _ ↦ 2, continuousOn_const, fun τ hτ ↦ ?_⟩
    have hdom := StronglyContinuousSemigroup.mem_id_domain (x τ)
    have hgen : S.generator ⟨x τ, S.generator_domain.symm ▸ hdom⟩ = 0 :=
      id_generator_apply_eq_zero (x τ) _
    have hd : HasDerivWithinAt x 2 (Set.Icc (s k) (t (k + 1))) τ := by
      have hd1 : HasDerivAt x 2 τ := by
        have h0 := ((hasDerivAt_id' τ).const_mul (2 : ℝ)).const_add (2 : ℝ)
        rwa [mul_one] at h0
      exact hd1.hasDerivWithinAt
    have hFx : F τ (x τ) = 2 := by
      have hk0 : k = 0 := by omega
      subst hk0
      rw [show s 0 = 0 from rfl, show t 1 = 1 from rfl] at hτ
      have hge2 : 2 ≤ 2 * (x τ - 1) := by dsimp only [x]; linarith [hτ.1]
      simp [F, min_eq_left hge2]
    refine ⟨hdom, hd, ?_⟩
    rw [hgen, hFx]
    simp [W]
  exact ⟨isImpulsePartition_unit, hF_cont, hF_ball, hh_lip, hu_adm,
    fun τ _ ↦ by norm_num [u], hu_mild, hx_cl,
    hx_cl.isImpulsiveMildSolutionNonlocal isImpulsePartition_unit hF_cont continuousOn_const hW,
    by norm_num [x, u]⟩

/-- **Full Disproof of Literal Local-Lipschitz Theorem 3.1 (`main.tex:95–105`) Across All
Controls.** For the system in `erratum_local_lipschitz_unbounded_trajectory_counterexample`,
`¬ IsTrajectoryControllable S F G 1 0 s t` holds: no piecewise-continuous control `(W₁, W₂)`
can uniquely steer the system along `u(τ) ≡ 2`. -/
theorem erratum_local_lipschitz_disproof :
    let S := StronglyContinuousSemigroup.id ℝ
    let F : ℝ → ℝ → ℝ := fun _ x ↦ 2 * Real.sqrt (max 0 (x - 2))
    let G : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let s : ℕ → ℝ := fun _ ↦ 0
    let t : ℕ → ℝ := fun _ ↦ 1
    ¬ IsTrajectoryControllable S F G 1 0 s t := by
  intro S F G s t hctrl
  obtain ⟨_, _, _, hu_adm, _, _, _, _, hx₂_mild, hne⟩ :=
    erratum_local_lipschitz_unbounded_trajectory_counterexample
  let u : ℝ → ℝ := fun _ ↦ 2
  let x₂ : ℝ → ℝ := fun τ ↦ 2 + τ ^ 2
  rw [isTrajectoryControllable_iff] at hctrl
  obtain ⟨W₁, W₂, hW, hu_mild, huniq⟩ := hctrl 2 2 u hu_adm
  have hW₁_zero : ∀ τ ∈ Set.Icc (0 : ℝ) 1, W₁ τ = 0 := by
    refine eq_zero_on_Icc_of_integral_eq_zero
      (((isPiecewiseContinuousControl_iff _ _ _ _ _).mp hW).1 0 le_rfl) fun τ hτ ↦ ?_
    have hduh := ((isImpulsiveMildSolution_iff _ _ _ _ _ _ _ _ _ _ _).mp hu_mild).2.2.2.1
      0 (by omega) τ (by simpa [s, t] using hτ)
    have hF2 : ∀ ζ : ℝ, F ζ (u ζ) = 0 := fun ζ ↦ by simp [F, u]
    have hint_eq : ∫ ζ in (0 : ℝ)..τ, S.realOperator (τ - ζ) (F ζ (u ζ) + W₁ ζ) =
        ∫ ζ in (0 : ℝ)..τ, W₁ ζ := by
      refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
      rw [Set.uIcc_of_le hτ.1] at hζ
      rw [hF2 ζ, zero_add]
      exact id_realOperator_eq_self (sub_nonneg.mpr hζ.2) _
    have hS0 : S.realOperator (τ - 0) 2 = 2 := by
      rw [sub_zero]
      exact id_realOperator_eq_self hτ.1 2
    rw [show s 0 = 0 from rfl, hS0, hint_eq] at hduh
    have hu2 : u τ = 2 := rfl
    linarith [hduh]
  have hx₂_mild' : IsImpulsiveMildSolution S F G 1 0 s t W₁ W₂ 2 x₂ := by
    obtain ⟨_, hx₂_cont, hx₂0, hx₂F, _⟩ := (isImpulsiveMildSolution_iff _ _ _ _ _ _ _ _ _ _ _).mp
      hx₂_mild
    rw [isImpulsiveMildSolution_iff]
    refine ⟨inferInstance, hx₂_cont, hx₂0, fun k hk τ hτ ↦ ?_, fun k hk1 hk0 ↦ by omega⟩
    have hk0 : k = 0 := by omega
    subst hk0
    have hsub := hx₂F 0 (by omega) τ hτ
    have hτ' : τ ∈ Set.Icc (0 : ℝ) 1 := by simpa [s, t] using hτ
    have hint_eq : ∫ ζ in s 0..τ, S.realOperator (τ - ζ) (F ζ (x₂ ζ) + W₁ ζ) =
        ∫ ζ in s 0..τ, S.realOperator (τ - ζ) (F ζ (x₂ ζ) + 0) := by
      refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
      rw [show s 0 = 0 from rfl, Set.uIcc_of_le hτ'.1] at hζ
      rw [hW₁_zero ζ ⟨hζ.1, hζ.2.trans hτ'.2⟩]
    rw [hint_eq]
    exact hsub
  exact hne (huniq x₂ hx₂_mild' 1 ⟨zero_le_one, le_rfl⟩)

end FullDisproofs

end Papers.arxiv_2202_06267
