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

public import Papers.arxiv_2202_06267.Duhamel

import Papers.arxiv_2202_06267.ClassicalControl

/-!
# Nonlocal Trajectory Controllability of Non-Instantaneous Impulsive Evolution Systems

Sufficient conditions for trajectory controllability of non-instantaneous impulsive semilinear
evolution systems on a real Banach space `X` subject to the nonlocal initial condition
`x(0) = h(x)`.

## Main declarations

* `Papers.arxiv_2202_06267.norm_sub_le_pow_mul_exp_mul_norm_sub_zero`: inductive Grönwall bound
  `‖x τ - u τ‖ ≤ M ^ (m + 1) * Real.exp (M * L * τ) * ‖x 0 - u 0‖` on the `m`-th impulse grid
  subinterval `[g m, g (m + 1)]` (`m ≤ 2 * p`).
* `Papers.arxiv_2202_06267.norm_restrictIcc_sub_le_of_impulsiveMildSolution`: uniform
  supremum-norm stability bound
  `‖restrictIcc hx_cont - restrictIcc hu_cont‖ ≤ M ^ (2 * p + 1) * exp(M * L * T₀) * ‖x 0 - u 0‖`.
* `Papers.arxiv_2202_06267.trajectoryControllableNonlocal_global`: global nonlocal trajectory
  controllability under `M ^ (2 * p + 1) * Real.exp (M * max L_F L_G * T₀) * l_h < 1`.
* `Papers.arxiv_2202_06267.trajectoryControllableNonlocalInBall`: ball-restricted nonlocal
  trajectory controllability (Theorem 4.1, Eq. (4.1)) under local Lipschitz hypotheses
  `(A2)–(A3)` on `Metric.ball 0 r` (`r ≤ r₀`) and `M ^ (2 * p + 1) * exp(M * L * T₀) * l_h < 1`.
* `Papers.arxiv_2202_06267.trajectoryControllableNonlocal_pointwise`: sharper specialization when
  `h y = g (y 0)` depends only on the initial state and `M * l_g < 1`.
* `Papers.arxiv_2202_06267.trajectoryControllableNonlocalInBall_pointwise`: ball-restricted local
  Lipschitz specialization when `h y = g (y 0)` and `M * l_g < 1`.

## Source correspondence

* `main.tex` (`arXiv:2202.06267v1`), Section 4:
  - Eqs. (4.1)–(4.9) and Theorem 4.1 (lines 244–391).

## Formalization notes

* Section 4 (`main.tex`, lines 252, 273, 306–313) writes `h : X → X` with `0 ≤ l_h ≤ 1` while
  applying `h(x)` to trajectories `x ∈ C([0, T₀], X)`, bounds `‖h(x) - h(u)‖ ≤ l_h ‖x(τ) - u(τ)‖`
  at arbitrary `τ ∈ [0, t₁)`, and divides by `1 - M l_h` without assuming `M l_h < 1`. Under
  standard Lean axioms, `trajectoryControllableNonlocalInBall` and
  `trajectoryControllableNonlocal_global` prove the corrected contraction condition
  `M ^ (2 * p + 1) * Real.exp (M * L * T₀) * l_h < 1` for general `h : C([0, T₀], X) → X`, while
  `trajectoryControllableNonlocal_pointwise` recovers the single-step threshold `M * l_g < 1` when
  `h y = g (y 0)` (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2202_06267

open TauCeti.Semigroups

section NonlocalControllability

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Single-subinterval Grönwall propagation from the left grid point `impulseGridPoint s t m` to
any `τ ∈ [impulseGridPoint s t m, impulseGridPoint s t (m + 1)]`. -/
private lemma norm_sub_le_mul_exp_sub_gridPoint [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {F G : ℝ → X → X}
    {T₀ : ℝ} {p : ℕ} {s t : ℕ → ℝ} (hp : IsImpulsePartition T₀ p s t)
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc 0 T₀ ×ˢ Set.univ))
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.Icc 0 T₀ ×ˢ Set.univ))
    {W₁ W₂ : ℝ → X} (hW : IsPiecewiseContinuousControl p s t W₁ W₂)
    {M L : ℝ} (hM1 : 1 ≤ M)
    (hS_bound : ∀ r ∈ Set.Icc 0 T₀, ‖S.realOperator r‖ ≤ M)
    (hL : 0 ≤ L) {x u : ℝ → X}
    (hF_lip : ∀ ζ ∈ Set.Icc 0 T₀, ‖F ζ (x ζ) - F ζ (u ζ)‖ ≤ L * ‖x ζ - u ζ‖)
    (hG_lip : ∀ ζ ∈ Set.Icc 0 T₀, ‖G ζ (x ζ) - G ζ (u ζ)‖ ≤ L * ‖x ζ - u ζ‖)
    (hx : IsImpulsiveMildSolution S F G T₀ p s t W₁ W₂ (x 0) x)
    (hu : IsImpulsiveMildSolution S F G T₀ p s t W₁ W₂ (u 0) u)
    {m : ℕ} (hm : m ≤ 2 * p)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (impulseGridPoint s t m) (impulseGridPoint s t (m + 1))) :
    ‖x τ - u τ‖ ≤
      M * ‖x (impulseGridPoint s t m) - u (impulseGridPoint s t m)‖ *
        Real.exp (M * L * (τ - impulseGridPoint s t m)) := by
  rw [isPiecewiseContinuousControl_iff] at hW
  rw [isImpulsiveMildSolution_iff] at hx hu
  let a := impulseGridPoint s t m
  let b := impulseGridPoint s t (m + 1)
  have ha0 : 0 ≤ a := (hp.impulseGridPoint_mem_Icc (m := m) (by omega)).1
  have hbT : b ≤ T₀ := (hp.impulseGridPoint_mem_Icc (m := m + 1) (by omega)).2
  have hab : a ≤ b := (hp.impulseGridPoint_lt_succ hm).le
  have hsub_ab : Set.Icc a b ⊆ Set.Icc 0 T₀ := Set.Icc_subset_Icc ha0 hbT
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hS_ab : ∀ r ∈ Set.Icc 0 (b - a), ‖S.realOperator r‖ ≤ M := fun r hr ↦
    hS_bound r ⟨hr.1, hr.2.trans (by linarith)⟩
  have hC : 0 ≤ M * ‖x a - u a‖ := mul_nonneg hM0 (norm_nonneg _)
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : k ≤ p := by omega
    have ha_eq : a = s k := by
      simp only [a, show k + k = 2 * k by omega, impulseGridPoint_two_mul]
    have hb_eq : b = t (k + 1) := by
      simp only [b, show k + k + 1 = 2 * k + 1 by omega, impulseGridPoint_two_mul_add_one]
    have hx_duh : ∀ r ∈ Set.Icc a b,
        x r = S.realOperator (r - a) (x a) +
          ∫ ζ in a..r, S.realOperator (r - ζ) (F ζ (x ζ) + W₁ ζ) := by
      intro r hr
      rw [ha_eq, hb_eq] at hr
      rw [ha_eq]
      exact hx.2.2.2.1 k hk r hr
    have hu_duh : ∀ r ∈ Set.Icc a b,
        u r = S.realOperator (r - a) (u a) +
          ∫ ζ in a..r, S.realOperator (r - ζ) (F ζ (u ζ) + W₁ ζ) := by
      intro r hr
      rw [ha_eq, hb_eq] at hr
      rw [ha_eq]
      exact hu.2.2.2.1 k hk r hr
    have hW₁_cont : ContinuousOn W₁ (Set.Icc a b) := by
      rw [ha_eq, hb_eq]
      exact hW.1 k hk
    have hF_ab : ContinuousOn (fun q : ℝ × X ↦ F q.1 q.2) (Set.Icc a b ×ˢ Set.univ) :=
      hF_cont.mono (Set.prod_mono hsub_ab Set.Subset.rfl)
    refine norm_sub_le_mul_exp_of_integral_ineq hab hC hM0 hL (hx.2.1.mono hsub_ab)
      (hu.2.1.mono hsub_ab) (fun r hr ↦ ?_) τ hτ
    exact norm_sub_le_add_integral_of_duhamel_sub (hx.2.1.mono hsub_ab) (hu.2.1.mono hsub_ab)
      hF_ab hM0 hS_ab (fun ζ hζ ↦ hF_lip ζ (hsub_ab hζ)) hx_duh hu_duh hW₁_cont hr
  · have hk1 : 1 ≤ k + 1 := by omega
    have hkp : k + 1 ≤ p := by omega
    have ha_eq : a = t (k + 1) := by
      simp only [a, impulseGridPoint_two_mul_add_one]
    have hb_eq : b = s (k + 1) := by
      simp only [b, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, impulseGridPoint_two_mul]
    have hx_duh : ∀ r ∈ Set.Icc a b,
        x r = S.realOperator (r - a) (x a) +
          ∫ ζ in a..r, S.realOperator (r - ζ) (G ζ (x ζ) + W₂ ζ) := by
      intro r hr
      rw [ha_eq, hb_eq] at hr
      rw [ha_eq]
      exact hx.2.2.2.2 (k + 1) hk1 hkp r hr
    have hu_duh : ∀ r ∈ Set.Icc a b,
        u r = S.realOperator (r - a) (u a) +
          ∫ ζ in a..r, S.realOperator (r - ζ) (G ζ (u ζ) + W₂ ζ) := by
      intro r hr
      rw [ha_eq, hb_eq] at hr
      rw [ha_eq]
      exact hu.2.2.2.2 (k + 1) hk1 hkp r hr
    have hW₂_cont : ContinuousOn W₂ (Set.Icc a b) := by
      rw [ha_eq, hb_eq]
      exact hW.2 (k + 1) hk1 hkp
    have hG_ab : ContinuousOn (fun q : ℝ × X ↦ G q.1 q.2) (Set.Icc a b ×ˢ Set.univ) :=
      hG_cont.mono (Set.prod_mono hsub_ab Set.Subset.rfl)
    refine norm_sub_le_mul_exp_of_integral_ineq hab hC hM0 hL (hx.2.1.mono hsub_ab)
      (hu.2.1.mono hsub_ab) (fun r hr ↦ ?_) τ hτ
    exact norm_sub_le_add_integral_of_duhamel_sub (hx.2.1.mono hsub_ab) (hu.2.1.mono hsub_ab)
      hG_ab hM0 hS_ab (fun ζ hζ ↦ hG_lip ζ (hsub_ab hζ)) hx_duh hu_duh hW₂_cont hr

/-- **Inductive Grönwall estimate across impulse subintervals.** For any `m ≤ 2 * p` and any
`τ ∈ [impulseGridPoint s t m, impulseGridPoint s t (m + 1)]`, two mild solutions `x, u` sharing the
same controls `(W₁, W₂)` satisfy
`‖x τ - u τ‖ ≤ M ^ (m + 1) * Real.exp (M * L * τ) * ‖x 0 - u 0‖`. -/
theorem norm_sub_le_pow_mul_exp_mul_norm_sub_zero [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {F G : ℝ → X → X}
    {T₀ : ℝ} {p : ℕ} {s t : ℕ → ℝ} (hp : IsImpulsePartition T₀ p s t)
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc 0 T₀ ×ˢ Set.univ))
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.Icc 0 T₀ ×ˢ Set.univ))
    {W₁ W₂ : ℝ → X} (hW : IsPiecewiseContinuousControl p s t W₁ W₂)
    {M L : ℝ} (hM1 : 1 ≤ M)
    (hS_bound : ∀ r ∈ Set.Icc 0 T₀, ‖S.realOperator r‖ ≤ M)
    (hL : 0 ≤ L) {x u : ℝ → X}
    (hF_lip : ∀ ζ ∈ Set.Icc 0 T₀, ‖F ζ (x ζ) - F ζ (u ζ)‖ ≤ L * ‖x ζ - u ζ‖)
    (hG_lip : ∀ ζ ∈ Set.Icc 0 T₀, ‖G ζ (x ζ) - G ζ (u ζ)‖ ≤ L * ‖x ζ - u ζ‖)
    (hx : IsImpulsiveMildSolution S F G T₀ p s t W₁ W₂ (x 0) x)
    (hu : IsImpulsiveMildSolution S F G T₀ p s t W₁ W₂ (u 0) u)
    {m : ℕ} (hm : m ≤ 2 * p)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (impulseGridPoint s t m) (impulseGridPoint s t (m + 1))) :
    ‖x τ - u τ‖ ≤ M ^ (m + 1) * Real.exp (M * L * τ) * ‖x 0 - u 0‖ := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  induction m generalizing τ with
  | zero =>
    have hstep := norm_sub_le_mul_exp_sub_gridPoint hp hF_cont hG_cont hW hM1 hS_bound hL
      hF_lip hG_lip hx hu hm hτ
    rw [hp.impulseGridPoint_zero, sub_zero] at hstep
    calc ‖x τ - u τ‖
        ≤ M * ‖x 0 - u 0‖ * Real.exp (M * L * τ) := hstep
      _ = M ^ (0 + 1) * Real.exp (M * L * τ) * ‖x 0 - u 0‖ := by rw [zero_add, pow_one]; ring
  | succ m ih =>
    let gm := impulseGridPoint s t (m + 1)
    have hgm_mem : gm ∈ Set.Icc (impulseGridPoint s t m) (impulseGridPoint s t (m + 1)) :=
      ⟨(hp.impulseGridPoint_lt_succ (by omega)).le, le_rfl⟩
    have hprev := ih (by omega) hgm_mem
    have hstep := norm_sub_le_mul_exp_sub_gridPoint hp hF_cont hG_cont hW hM1 hS_bound hL
      hF_lip hG_lip hx hu hm hτ
    have hexp_nn : 0 ≤ Real.exp (M * L * (τ - gm)) := Real.exp_nonneg _
    calc ‖x τ - u τ‖
        ≤ M * ‖x gm - u gm‖ * Real.exp (M * L * (τ - gm)) := hstep
      _ ≤ M * (M ^ (m + 1) * Real.exp (M * L * gm) * ‖x 0 - u 0‖) *
            Real.exp (M * L * (τ - gm)) := by
          gcongr
      _ = (M * M ^ (m + 1)) * (Real.exp (M * L * gm) * Real.exp (M * L * (τ - gm))) *
            ‖x 0 - u 0‖ := by ring
      _ = M ^ (m + 2) * Real.exp (M * L * τ) * ‖x 0 - u 0‖ := by
          rw [← pow_succ', ← Real.exp_add]
          congr 2
          ring

/-- Pointwise stability estimate across the entire interval `[0, T₀]`. -/
private lemma norm_sub_le_max_pow_mul_exp_mul_norm_sub_zero [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {F G : ℝ → X → X}
    {T₀ : ℝ} {p : ℕ} {s t : ℕ → ℝ} (hp : IsImpulsePartition T₀ p s t)
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc 0 T₀ ×ˢ Set.univ))
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.Icc 0 T₀ ×ˢ Set.univ))
    {W₁ W₂ : ℝ → X} (hW : IsPiecewiseContinuousControl p s t W₁ W₂)
    {M L : ℝ} (hM1 : 1 ≤ M)
    (hS_bound : ∀ r ∈ Set.Icc 0 T₀, ‖S.realOperator r‖ ≤ M)
    (hL : 0 ≤ L) {x u : ℝ → X}
    (hF_lip : ∀ ζ ∈ Set.Icc 0 T₀, ‖F ζ (x ζ) - F ζ (u ζ)‖ ≤ L * ‖x ζ - u ζ‖)
    (hG_lip : ∀ ζ ∈ Set.Icc 0 T₀, ‖G ζ (x ζ) - G ζ (u ζ)‖ ≤ L * ‖x ζ - u ζ‖)
    (hx : IsImpulsiveMildSolution S F G T₀ p s t W₁ W₂ (x 0) x)
    (hu : IsImpulsiveMildSolution S F G T₀ p s t W₁ W₂ (u 0) u)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T₀) :
    ‖x τ - u τ‖ ≤ M ^ (2 * p + 1) * Real.exp (M * L * T₀) * ‖x 0 - u 0‖ := by
  obtain ⟨m, hm, hτm⟩ := hp.exists_mem_impulseGridInterval hτ
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hpow : M ^ (m + 1) ≤ M ^ (2 * p + 1) := pow_le_pow_right₀ hM1 (by omega)
  have hexp : Real.exp (M * L * τ) ≤ Real.exp (M * L * T₀) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2 (mul_nonneg hM0 hL))
  calc ‖x τ - u τ‖
      ≤ M ^ (m + 1) * Real.exp (M * L * τ) * ‖x 0 - u 0‖ :=
        norm_sub_le_pow_mul_exp_mul_norm_sub_zero hp hF_cont hG_cont hW hM1 hS_bound hL
          hF_lip hG_lip hx hu hm hτm
    _ ≤ M ^ (2 * p + 1) * Real.exp (M * L * T₀) * ‖x 0 - u 0‖ := by
        gcongr

/-- **Supremum-norm stability bound on `C([0, T₀], X)`.** Any two impulsive mild solutions `x, u`
sharing controls `(W₁, W₂)` satisfy
`‖restrictIcc hx_cont - restrictIcc hu_cont‖ ≤
  M ^ (2 * p + 1) * Real.exp (M * L * T₀) * ‖x 0 - u 0‖`. -/
theorem norm_restrictIcc_sub_le_of_impulsiveMildSolution [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {F G : ℝ → X → X}
    {T₀ : ℝ} {p : ℕ} {s t : ℕ → ℝ} (hp : IsImpulsePartition T₀ p s t)
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc 0 T₀ ×ˢ Set.univ))
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.Icc 0 T₀ ×ˢ Set.univ))
    {W₁ W₂ : ℝ → X} (hW : IsPiecewiseContinuousControl p s t W₁ W₂)
    {M L : ℝ} (hM1 : 1 ≤ M)
    (hS_bound : ∀ r ∈ Set.Icc 0 T₀, ‖S.realOperator r‖ ≤ M)
    (hL : 0 ≤ L) {x u : ℝ → X}
    (hx_cont : ContinuousOn x (Set.Icc 0 T₀)) (hu_cont : ContinuousOn u (Set.Icc 0 T₀))
    (hF_lip : ∀ ζ ∈ Set.Icc 0 T₀, ‖F ζ (x ζ) - F ζ (u ζ)‖ ≤ L * ‖x ζ - u ζ‖)
    (hG_lip : ∀ ζ ∈ Set.Icc 0 T₀, ‖G ζ (x ζ) - G ζ (u ζ)‖ ≤ L * ‖x ζ - u ζ‖)
    (hx : IsImpulsiveMildSolution S F G T₀ p s t W₁ W₂ (x 0) x)
    (hu : IsImpulsiveMildSolution S F G T₀ p s t W₁ W₂ (u 0) u) :
    ‖restrictIcc hx_cont - restrictIcc hu_cont‖ ≤
      M ^ (2 * p + 1) * Real.exp (M * L * T₀) * ‖x 0 - u 0‖ := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hC : 0 ≤ M ^ (2 * p + 1) * Real.exp (M * L * T₀) * ‖x 0 - u 0‖ := by positivity
  refine norm_restrictIcc_sub_le hx_cont hu_cont hC fun τ hτ ↦ ?_
  exact norm_sub_le_max_pow_mul_exp_mul_norm_sub_zero hp hF_cont hG_cont hW hM1 hS_bound hL
    hF_lip hG_lip hx hu hτ

/-- Contraction uniqueness on `[0, T₀]` for two nonlocal mild solutions sharing controls
`(W₁, W₂)` when `F` and `G` are Lipschitz along `(x, u)` with constant `L`. -/
private lemma eqOn_Icc_of_impulsiveMildSolutionNonlocal [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {F G : ℝ → X → X}
    {T₀ : ℝ} {p : ℕ} {s t : ℕ → ℝ} (hp : IsImpulsePartition T₀ p s t)
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc 0 T₀ ×ˢ Set.univ))
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.Icc 0 T₀ ×ˢ Set.univ))
    {W₁ W₂ : ℝ → X} (hW : IsPiecewiseContinuousControl p s t W₁ W₂)
    {M L l_h : ℝ} (hM1 : 1 ≤ M)
    (hS_bound : ∀ r ∈ Set.Icc 0 T₀, ‖S.realOperator r‖ ≤ M)
    (hL : 0 ≤ L) (hl_h : 0 ≤ l_h)
    {h : C(Set.Icc (0 : ℝ) T₀, X) → X}
    (hh_lip : ∀ y₁ y₂ : C(Set.Icc (0 : ℝ) T₀, X), ‖h y₁ - h y₂‖ ≤ l_h * ‖y₁ - y₂‖)
    (hcontr : M ^ (2 * p + 1) * Real.exp (M * L * T₀) * l_h < 1)
    {x u : ℝ → X}
    (hF_lip : ∀ ζ ∈ Set.Icc 0 T₀, ‖F ζ (x ζ) - F ζ (u ζ)‖ ≤ L * ‖x ζ - u ζ‖)
    (hG_lip : ∀ ζ ∈ Set.Icc 0 T₀, ‖G ζ (x ζ) - G ζ (u ζ)‖ ≤ L * ‖x ζ - u ζ‖)
    (hx : IsImpulsiveMildSolutionNonlocal S F G T₀ h p s t W₁ W₂ x)
    (hu : IsImpulsiveMildSolutionNonlocal S F G T₀ h p s t W₁ W₂ u) :
    ∀ τ ∈ Set.Icc 0 T₀, x τ = u τ := by
  rw [isImpulsiveMildSolutionNonlocal_iff] at hx hu
  obtain ⟨hx_cont, hx_mild⟩ := hx
  obtain ⟨hu_cont, hu_mild⟩ := hu
  rw [isImpulsiveMildSolution_iff] at hx_mild hu_mild
  have hx_mild0 : IsImpulsiveMildSolution S F G T₀ p s t W₁ W₂ (x 0) x := by
    rw [isImpulsiveMildSolution_iff]
    exact ⟨hx_mild.1, hx_mild.2.1, rfl, hx_mild.2.2.2⟩
  have hu_mild0 : IsImpulsiveMildSolution S F G T₀ p s t W₁ W₂ (u 0) u := by
    rw [isImpulsiveMildSolution_iff]
    exact ⟨hu_mild.1, hu_mild.2.1, rfl, hu_mild.2.2.2⟩
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hpref_nn : 0 ≤ M ^ (2 * p + 1) * Real.exp (M * L * T₀) := by positivity
  let d := ‖restrictIcc hx_cont - restrictIcc hu_cont‖
  let c := M ^ (2 * p + 1) * Real.exp (M * L * T₀) * l_h
  have _hc_nn : 0 ≤ c := mul_nonneg hpref_nn hl_h
  have hd_le_sup := norm_restrictIcc_sub_le_of_impulsiveMildSolution hp hF_cont hG_cont hW
    hM1 hS_bound hL hx_cont hu_cont hF_lip hG_lip hx_mild0 hu_mild0
  have h0_le : ‖x 0 - u 0‖ ≤ l_h * d := by
    rw [hx_mild.2.2.1, hu_mild.2.2.1]
    exact hh_lip (restrictIcc hx_cont) (restrictIcc hu_cont)
  have hd_le : d ≤ c * d := by
    calc d ≤ M ^ (2 * p + 1) * Real.exp (M * L * T₀) * ‖x 0 - u 0‖ := hd_le_sup
      _ ≤ M ^ (2 * p + 1) * Real.exp (M * L * T₀) * (l_h * d) :=
          mul_le_mul_of_nonneg_left h0_le hpref_nn
      _ = c * d := (mul_assoc _ _ _).symm
  have hd_le_zero : d ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hlt : c * d < 1 * d := mul_lt_mul_of_pos_right hcontr hpos
    linarith
  have hd_zero : d = 0 := le_antisymm hd_le_zero (norm_nonneg _)
  have hres_eq : restrictIcc hx_cont = restrictIcc hu_cont :=
    sub_eq_zero.mp (norm_eq_zero.mp hd_zero)
  intro τ hτ
  have hpt := DFunLike.congr_fun hres_eq ⟨τ, hτ⟩
  simpa [restrictIcc_apply] using hpt

/-- Admissible nonlocal trajectories admit piecewise-continuous feedback controls realizing `u`
as a nonlocal mild solution. -/
private lemma feedbackControl_nonlocal_props [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {F G : ℝ → X → X}
    {T₀ : ℝ} {h : C(Set.Icc (0 : ℝ) T₀, X) → X} {p : ℕ} {s t : ℕ → ℝ}
    (hp : IsImpulsePartition T₀ p s t)
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc 0 T₀ ×ˢ Set.univ))
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.Icc 0 T₀ ×ˢ Set.univ))
    {x₁ : X} {u : ℝ → X} (hu : IsAdmissibleTrajectoryNonlocal S T₀ h p s t x₁ u) :
    IsPiecewiseContinuousControl p s t (feedbackControl₁ S F p s t u)
      (feedbackControl₂ S G p s t u) ∧
      IsImpulsiveMildSolutionNonlocal S F G T₀ h p s t
        (feedbackControl₁ S F p s t u) (feedbackControl₂ S G p s t u) u := by
  have hu' := hu
  rw [isAdmissibleTrajectoryNonlocal_iff] at hu'
  obtain ⟨_, hu_adm⟩ := hu'
  exact ⟨isPiecewiseContinuousControl_feedback hp hF_cont hG_cont hu_adm,
    isImpulsiveMildSolutionNonlocal_feedback hp hF_cont hG_cont hu⟩

/-- **Global nonlocal trajectory controllability.** Under `(A1)` `S` uniformly bounded by
`1 ≤ M` on `[0, T₀]`, globally Lipschitz nonlinearities `F, G` with constants `L_F, L_G ≥ 0`,
and `(A4)` `h : C([0, T₀], X) → X` Lipschitz with constant `l_h ≥ 0` satisfying the contraction
condition `M ^ (2 * p + 1) * Real.exp (M * max L_F L_G * T₀) * l_h < 1`, the nonlocal
non-instantaneous impulsive system is trajectory controllable on `[0, T₀]`. -/
theorem trajectoryControllableNonlocal_global [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {F G : ℝ → X → X}
    {T₀ : ℝ} {p : ℕ} {s t : ℕ → ℝ} (hp : IsImpulsePartition T₀ p s t)
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc 0 T₀ ×ˢ Set.univ))
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.Icc 0 T₀ ×ˢ Set.univ))
    {M L_F L_G l_h : ℝ} (hM1 : 1 ≤ M)
    (hS_bound : ∀ r ∈ Set.Icc 0 T₀, ‖S.realOperator r‖ ≤ M)
    (hL_F : 0 ≤ L_F)
    (hF_lip : ∀ τ ∈ Set.Icc 0 T₀, ∀ x₁ x₂ : X, ‖F τ x₁ - F τ x₂‖ ≤ L_F * ‖x₁ - x₂‖)
    (_hL_G : 0 ≤ L_G)
    (hG_lip : ∀ τ ∈ Set.Icc 0 T₀, ∀ x₁ x₂ : X, ‖G τ x₁ - G τ x₂‖ ≤ L_G * ‖x₁ - x₂‖)
    {h : C(Set.Icc (0 : ℝ) T₀, X) → X} (hl_h : 0 ≤ l_h)
    (hh_lip : ∀ y₁ y₂ : C(Set.Icc (0 : ℝ) T₀, X), ‖h y₁ - h y₂‖ ≤ l_h * ‖y₁ - y₂‖)
    (hcontr : M ^ (2 * p + 1) * Real.exp (M * max L_F L_G * T₀) * l_h < 1) :
    IsTrajectoryControllableNonlocal S F G T₀ h p s t := by
  rw [isTrajectoryControllableNonlocal_iff]
  intro x₁ u hu
  obtain ⟨hW, hu_sol⟩ := feedbackControl_nonlocal_props hp hF_cont hG_cont hu
  refine ⟨feedbackControl₁ S F p s t u, feedbackControl₂ S G p s t u, hW, hu_sol,
    fun x hx ↦ ?_⟩
  let L := max L_F L_G
  have hL : 0 ≤ L := le_max_of_le_left hL_F
  refine eqOn_Icc_of_impulsiveMildSolutionNonlocal hp hF_cont hG_cont hW hM1 hS_bound hL hl_h
    hh_lip hcontr (fun ζ hζ ↦ ?_) (fun ζ hζ ↦ ?_) hx hu_sol
  · exact (hF_lip ζ hζ (x ζ) (u ζ)).trans
      (mul_le_mul_of_nonneg_right (le_max_left L_F L_G) (norm_nonneg _))
  · exact (hG_lip ζ hζ (x ζ) (u ζ)).trans
      (mul_le_mul_of_nonneg_right (le_max_right L_F L_G) (norm_nonneg _))

/-- **Theorem 4.1 (Eq. (4.1), `main.tex:245,265–276`): Nonlocal trajectory controllability in
`Metric.ball 0 r₀`.** Under `(A1)` `S` uniformly bounded by `1 ≤ M` on `[0, T₀]`, local Lipschitz
conditions `(A2)–(A3)` for `F, G` on `Metric.ball (0 : X) r` (`r ≤ r₀`) with
`L = max (l_F r₀) (l_G r₀)`, and `(A4)` `h : C([0, T₀], X) → X` Lipschitz with constant `l_h ≥ 0`
satisfying `M ^ (2 * p + 1) * Real.exp (M * L * T₀) * l_h < 1`, the nonlocal system is trajectory
controllable in `Metric.ball 0 r₀`. -/
theorem trajectoryControllableNonlocalInBall [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {F G : ℝ → X → X}
    {T₀ : ℝ} {p : ℕ} {s t : ℕ → ℝ} (hp : IsImpulsePartition T₀ p s t)
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc 0 T₀ ×ˢ Set.univ))
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.Icc 0 T₀ ×ˢ Set.univ))
    {M : ℝ} (hM1 : 1 ≤ M)
    (hS_bound : ∀ r ∈ Set.Icc 0 T₀, ‖S.realOperator r‖ ≤ M)
    {l_F l_G : ℝ → ℝ} {r₀ l_h : ℝ} (hr₀ : 0 < r₀)
    (hl_F_nonneg : ∀ r, 0 ≤ r → 0 ≤ l_F r)
    (_hl_F_mono : MonotoneOn l_F (Set.Ici 0))
    (hF_lip : ∀ r ≤ r₀, ∀ τ ∈ Set.Icc 0 T₀, ∀ x₁ ∈ Metric.ball (0 : X) r,
      ∀ x₂ ∈ Metric.ball (0 : X) r, ‖F τ x₁ - F τ x₂‖ ≤ l_F r * ‖x₁ - x₂‖)
    (_hl_G_nonneg : ∀ r, 0 ≤ r → 0 ≤ l_G r)
    (_hl_G_mono : MonotoneOn l_G (Set.Ici 0))
    (hG_lip : ∀ r ≤ r₀, ∀ τ ∈ Set.Icc 0 T₀, ∀ x₁ ∈ Metric.ball (0 : X) r,
      ∀ x₂ ∈ Metric.ball (0 : X) r, ‖G τ x₁ - G τ x₂‖ ≤ l_G r * ‖x₁ - x₂‖)
    {h : C(Set.Icc (0 : ℝ) T₀, X) → X} (hl_h : 0 ≤ l_h)
    (hh_lip : ∀ y₁ y₂ : C(Set.Icc (0 : ℝ) T₀, X), ‖h y₁ - h y₂‖ ≤ l_h * ‖y₁ - y₂‖)
    (hcontr : M ^ (2 * p + 1) * Real.exp (M * max (l_F r₀) (l_G r₀) * T₀) * l_h < 1) :
    IsTrajectoryControllableNonlocalInBall S F G T₀ h p s t r₀ := by
  rw [isTrajectoryControllableNonlocalInBall_iff]
  intro x₁ u hu hu_ball
  obtain ⟨hW, hu_sol⟩ := feedbackControl_nonlocal_props hp hF_cont hG_cont hu
  refine ⟨feedbackControl₁ S F p s t u, feedbackControl₂ S G p s t u, hW, hu_sol,
    fun x hx hx_ball ↦ ?_⟩
  let L := max (l_F r₀) (l_G r₀)
  have hL : 0 ≤ L := le_max_of_le_left (hl_F_nonneg r₀ hr₀.le)
  refine eqOn_Icc_of_impulsiveMildSolutionNonlocal hp hF_cont hG_cont hW hM1 hS_bound hL hl_h
    hh_lip hcontr (fun ζ hζ ↦ ?_) (fun ζ hζ ↦ ?_) hx hu_sol
  · have hxζ : x ζ ∈ Metric.ball (0 : X) r₀ := by
      simpa [Metric.mem_ball, dist_zero_right] using hx_ball ζ hζ
    have huζ : u ζ ∈ Metric.ball (0 : X) r₀ := by
      simpa [Metric.mem_ball, dist_zero_right] using hu_ball ζ hζ
    exact (hF_lip r₀ le_rfl ζ hζ (x ζ) hxζ (u ζ) huζ).trans
      (mul_le_mul_of_nonneg_right (le_max_left (l_F r₀) (l_G r₀)) (norm_nonneg _))
  · have hxζ : x ζ ∈ Metric.ball (0 : X) r₀ := by
      simpa [Metric.mem_ball, dist_zero_right] using hx_ball ζ hζ
    have huζ : u ζ ∈ Metric.ball (0 : X) r₀ := by
      simpa [Metric.mem_ball, dist_zero_right] using hu_ball ζ hζ
    exact (hG_lip r₀ le_rfl ζ hζ (x ζ) hxζ (u ζ) huζ).trans
      (mul_le_mul_of_nonneg_right (le_max_right (l_F r₀) (l_G r₀)) (norm_nonneg _))

/-- **Pointwise nonlocal specialization.** When `h y = g (y 0)` depends only on the initial
state `y 0` via a Lipschitz map `g : X → X` with constant `0 ≤ l_g` satisfying `M * l_g < 1`,
`‖x 0 - u 0‖ ≤ M * l_g * ‖x 0 - u 0‖` forces `x 0 = u 0`, and propagation across all `2 * p + 1`
subintervals yields `x τ = u τ` on `[0, T₀]` without requiring
`M ^ (2 * p + 1) * Real.exp (M * L * T₀) * l_g < 1`. -/
theorem trajectoryControllableNonlocal_pointwise [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {F G : ℝ → X → X}
    {T₀ : ℝ} {p : ℕ} {s t : ℕ → ℝ} (hp : IsImpulsePartition T₀ p s t)
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc 0 T₀ ×ˢ Set.univ))
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.Icc 0 T₀ ×ˢ Set.univ))
    {M L_F L_G l_g : ℝ} (hM1 : 1 ≤ M)
    (hS_bound : ∀ r ∈ Set.Icc 0 T₀, ‖S.realOperator r‖ ≤ M)
    (hL_F : 0 ≤ L_F)
    (hF_lip : ∀ τ ∈ Set.Icc 0 T₀, ∀ x₁ x₂ : X, ‖F τ x₁ - F τ x₂‖ ≤ L_F * ‖x₁ - x₂‖)
    (_hL_G : 0 ≤ L_G)
    (hG_lip : ∀ τ ∈ Set.Icc 0 T₀, ∀ x₁ x₂ : X, ‖G τ x₁ - G τ x₂‖ ≤ L_G * ‖x₁ - x₂‖)
    {h : C(Set.Icc (0 : ℝ) T₀, X) → X} {g : X → X}
    (hh_eq : ∀ y : C(Set.Icc (0 : ℝ) T₀, X), h y = g (y ⟨0, le_rfl, hp.T₀_pos.le⟩))
    (_hl_g : 0 ≤ l_g)
    (hg_lip : ∀ x₁ x₂ : X, ‖g x₁ - g x₂‖ ≤ l_g * ‖x₁ - x₂‖)
    (hMl : M * l_g < 1) :
    IsTrajectoryControllableNonlocal S F G T₀ h p s t := by
  rw [isTrajectoryControllableNonlocal_iff]
  intro x₁ u hu
  obtain ⟨hW, hu_sol⟩ := feedbackControl_nonlocal_props hp hF_cont hG_cont hu
  refine ⟨feedbackControl₁ S F p s t u, feedbackControl₂ S G p s t u, hW, hu_sol,
    fun x hx τ hτ ↦ ?_⟩
  rw [isImpulsiveMildSolutionNonlocal_iff] at hx
  obtain ⟨hx_cont, hx_mild⟩ := hx
  have hu_sol' := hu_sol
  rw [isImpulsiveMildSolutionNonlocal_iff] at hu_sol'
  obtain ⟨hu_cont, hu_mild⟩ := hu_sol'
  rw [isImpulsiveMildSolution_iff] at hx_mild hu_mild
  have hx0 : x 0 = g (x 0) := by
    calc x 0 = h (restrictIcc hx_cont) := hx_mild.2.2.1
      _ = g (x 0) := by rw [hh_eq, restrictIcc_apply]
  have hu0 : u 0 = g (u 0) := by
    calc u 0 = h (restrictIcc hu_cont) := hu_mild.2.2.1
      _ = g (u 0) := by rw [hh_eq, restrictIcc_apply]
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have h0_le : ‖x 0 - u 0‖ ≤ (M * l_g) * ‖x 0 - u 0‖ := by
    calc ‖x 0 - u 0‖
        = 1 * ‖g (x 0) - g (u 0)‖ := by
            conv_lhs => rw [hx0, hu0]
            rw [one_mul]
      _ ≤ M * (l_g * ‖x 0 - u 0‖) :=
          mul_le_mul hM1 (hg_lip (x 0) (u 0)) (norm_nonneg _) hM0
      _ = (M * l_g) * ‖x 0 - u 0‖ := (mul_assoc M l_g _).symm
  have h0_le_zero : ‖x 0 - u 0‖ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hlt : (M * l_g) * ‖x 0 - u 0‖ < 1 * ‖x 0 - u 0‖ := mul_lt_mul_of_pos_right hMl hpos
    linarith
  have h0_zero : ‖x 0 - u 0‖ = 0 := le_antisymm h0_le_zero (norm_nonneg _)
  have hx_mild0 : IsImpulsiveMildSolution S F G T₀ p s t
      (feedbackControl₁ S F p s t u) (feedbackControl₂ S G p s t u) (x 0) x := by
    rw [isImpulsiveMildSolution_iff]
    exact ⟨hx_mild.1, hx_mild.2.1, rfl, hx_mild.2.2.2⟩
  have hu_mild0 : IsImpulsiveMildSolution S F G T₀ p s t
      (feedbackControl₁ S F p s t u) (feedbackControl₂ S G p s t u) (u 0) u := by
    rw [isImpulsiveMildSolution_iff]
    exact ⟨hu_mild.1, hu_mild.2.1, rfl, hu_mild.2.2.2⟩
  let L := max L_F L_G
  have hL : 0 ≤ L := le_max_of_le_left hL_F
  have hτ_le := norm_sub_le_max_pow_mul_exp_mul_norm_sub_zero hp hF_cont hG_cont hW
    hM1 hS_bound hL
    (fun ζ hζ ↦ (hF_lip ζ hζ (x ζ) (u ζ)).trans
      (mul_le_mul_of_nonneg_right (le_max_left L_F L_G) (norm_nonneg _)))
    (fun ζ hζ ↦ (hG_lip ζ hζ (x ζ) (u ζ)).trans
      (mul_le_mul_of_nonneg_right (le_max_right L_F L_G) (norm_nonneg _)))
    hx_mild0 hu_mild0 hτ
  rw [h0_zero, mul_zero] at hτ_le
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hτ_le (norm_nonneg _)))

/-- **Ball-restricted pointwise nonlocal specialization.** Under local Lipschitz conditions
`(A2)–(A3)` on `Metric.ball 0 r` (`r ≤ r₀`) and pointwise nonlocal condition `h y = g (y 0)` with
`M * l_g < 1`, any admissible nonlocal trajectory `u` staying inside `Metric.ball 0 r₀` is uniquely
realized across all nonlocal mild solutions (without restricting `x` to `Metric.ball 0 r₀`). -/
theorem trajectoryControllableNonlocalInBall_pointwise [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {F G : ℝ → X → X}
    {T₀ : ℝ} {p : ℕ} {s t : ℕ → ℝ} (hp : IsImpulsePartition T₀ p s t)
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc 0 T₀ ×ˢ Set.univ))
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.Icc 0 T₀ ×ˢ Set.univ))
    {M : ℝ} (hM1 : 1 ≤ M)
    (_hS_bound : ∀ r ∈ Set.Icc 0 T₀, ‖S.realOperator r‖ ≤ M)
    {l_F l_G : ℝ → ℝ} {r₀ l_g : ℝ} (hr₀ : 0 < r₀)
    (hl_F_nonneg : ∀ r, 0 ≤ r → 0 ≤ l_F r)
    (_hl_F_mono : MonotoneOn l_F (Set.Ici 0))
    (hF_lip : ∀ r ≤ r₀, ∀ τ ∈ Set.Icc 0 T₀, ∀ x₁ ∈ Metric.ball (0 : X) r,
      ∀ x₂ ∈ Metric.ball (0 : X) r, ‖F τ x₁ - F τ x₂‖ ≤ l_F r * ‖x₁ - x₂‖)
    (hl_G_nonneg : ∀ r, 0 ≤ r → 0 ≤ l_G r)
    (_hl_G_mono : MonotoneOn l_G (Set.Ici 0))
    (hG_lip : ∀ r ≤ r₀, ∀ τ ∈ Set.Icc 0 T₀, ∀ x₁ ∈ Metric.ball (0 : X) r,
      ∀ x₂ ∈ Metric.ball (0 : X) r, ‖G τ x₁ - G τ x₂‖ ≤ l_G r * ‖x₁ - x₂‖)
    {h : C(Set.Icc (0 : ℝ) T₀, X) → X} {g : X → X}
    (hh_eq : ∀ y : C(Set.Icc (0 : ℝ) T₀, X), h y = g (y ⟨0, le_rfl, hp.T₀_pos.le⟩))
    (_hl_g : 0 ≤ l_g)
    (hg_lip : ∀ x₁ x₂ : X, ‖g x₁ - g x₂‖ ≤ l_g * ‖x₁ - x₂‖)
    (hMl : M * l_g < 1) :
    ∀ x₁ : X, ∀ u : ℝ → X, IsAdmissibleTrajectoryNonlocal S T₀ h p s t x₁ u →
      (∀ τ ∈ Set.Icc 0 T₀, ‖u τ‖ < r₀) →
      ∃ W₁ W₂ : ℝ → X, IsPiecewiseContinuousControl p s t W₁ W₂ ∧
        IsImpulsiveMildSolutionNonlocal S F G T₀ h p s t W₁ W₂ u ∧
        ∀ x : ℝ → X, IsImpulsiveMildSolutionNonlocal S F G T₀ h p s t W₁ W₂ x →
          ∀ τ ∈ Set.Icc 0 T₀, x τ = u τ := by
  intro x₁ u hu hu_ball
  obtain ⟨hW, hu_sol⟩ := feedbackControl_nonlocal_props hp hF_cont hG_cont hu
  refine ⟨feedbackControl₁ S F p s t u, feedbackControl₂ S G p s t u, hW, hu_sol, fun x hx ↦ ?_⟩
  rw [isImpulsiveMildSolutionNonlocal_iff] at hx
  obtain ⟨hx_cont, hx_mild⟩ := hx
  have hu_sol' := hu_sol
  rw [isImpulsiveMildSolutionNonlocal_iff] at hu_sol'
  obtain ⟨hu_cont, hu_mild⟩ := hu_sol'
  rw [isImpulsiveMildSolution_iff] at hx_mild hu_mild
  have hx0 : x 0 = g (x 0) := by
    calc x 0 = h (restrictIcc hx_cont) := hx_mild.2.2.1
      _ = g (x 0) := by rw [hh_eq, restrictIcc_apply]
  have hu0 : u 0 = g (u 0) := by
    calc u 0 = h (restrictIcc hu_cont) := hu_mild.2.2.1
      _ = g (u 0) := by rw [hh_eq, restrictIcc_apply]
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have h0_le : ‖x 0 - u 0‖ ≤ (M * l_g) * ‖x 0 - u 0‖ := by
    calc ‖x 0 - u 0‖
        = 1 * ‖g (x 0) - g (u 0)‖ := by
            conv_lhs => rw [hx0, hu0]
            rw [one_mul]
      _ ≤ M * (l_g * ‖x 0 - u 0‖) :=
          mul_le_mul hM1 (hg_lip (x 0) (u 0)) (norm_nonneg _) hM0
      _ = (M * l_g) * ‖x 0 - u 0‖ := (mul_assoc M l_g _).symm
  have h0_le_zero : ‖x 0 - u 0‖ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hlt : (M * l_g) * ‖x 0 - u 0‖ < 1 * ‖x 0 - u 0‖ := mul_lt_mul_of_pos_right hMl hpos
    linarith
  have hx0_eq : x 0 = u 0 := sub_eq_zero.mp (norm_le_zero_iff.mp h0_le_zero)
  have hx_mild0 : IsImpulsiveMildSolution S F G T₀ p s t
      (feedbackControl₁ S F p s t u) (feedbackControl₂ S G p s t u) (u 0) x := by
    rw [isImpulsiveMildSolution_iff]
    exact ⟨hx_mild.1, hx_mild.2.1, hx0_eq, hx_mild.2.2.2⟩
  have hu_mild0 : IsImpulsiveMildSolution S F G T₀ p s t
      (feedbackControl₁ S F p s t u) (feedbackControl₂ S G p s t u) (u 0) u := by
    rw [isImpulsiveMildSolution_iff]
    exact ⟨hu_mild.1, hu_mild.2.1, rfl, hu_mild.2.2.2⟩
  exact eqOn_of_impulsiveMildSolution_ball hp hF_cont hG_cont hW hr₀
    (fun r hr_pos hr_le ↦ ⟨l_F r, hl_F_nonneg r hr_pos.le, hF_lip r hr_le⟩)
    (fun r hr_pos hr_le ↦ ⟨l_G r, hl_G_nonneg r hr_pos.le, hG_lip r hr_le⟩)
    hu_ball hx_mild0 hu_mild0

end NonlocalControllability

end Papers.arxiv_2202_06267
