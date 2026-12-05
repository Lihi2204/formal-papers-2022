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

import Mathlib.Topology.Order.Compact

/-!
# Trajectory and Complete Controllability with Classical Initial Conditions

Uniqueness of impulsive mild solutions under global and local Lipschitz nonlinearities and
trajectory/complete controllability of the non-instantaneous impulsive semilinear evolution system
with classical initial condition `x(0) = x₀`.

## Main declarations

* `Papers.arxiv_2202_06267.eqOn_of_impulsiveMildSolution_global`: uniqueness of classical
  impulsive mild solutions under global Lipschitz bounds on `[0, T₀]`.
* `Papers.arxiv_2202_06267.eqOn_of_impulsiveMildSolution_ball`: uniqueness of classical
  impulsive mild solutions when `u` remains inside `Metric.ball 0 r₀` and `F, G` are locally
  Lipschitz on balls `Metric.ball 0 r` (`r ≤ r₀`).
* `Papers.arxiv_2202_06267.trajectoryControllableInBall_classical`: local-Lipschitz trajectory
  controllability in `Metric.ball 0 r₀` for the classical impulsive evolution system.
* `Papers.arxiv_2202_06267.trajectoryControllable_classical`: global-Lipschitz trajectory
  controllability for the classical impulsive evolution system.
* `Papers.arxiv_2202_06267.completelyControllableInBall_classical`,
  `Papers.arxiv_2202_06267.completelyControllable_classical`: complete controllability corollaries
  on `Metric.ball 0 r₀ ∩ S.domain` and `S.domain`.

## Source correspondence

* `main.tex` (`arXiv:2202.06267v1`):
  - Section 3: Eq. (3.1), Theorem 3.1, and complete controllability corollaries.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2202_06267

open TauCeti.Semigroups

section ClassicalControllability

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem eqOn_Icc_of_duhamel_global [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {a b : ℝ} (hab : a ≤ b)
    {H : ℝ → X → X} {W x u : ℝ → X}
    (hx_cont : ContinuousOn x (Set.Icc a b)) (hu_cont : ContinuousOn u (Set.Icc a b))
    (hH_cont : ContinuousOn (Function.uncurry H) (Set.Icc a b ×ˢ Set.univ))
    (hW_cont : ContinuousOn W (Set.Icc a b))
    {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hS_bound : ∀ r ∈ Set.Icc 0 (b - a), ‖S.realOperator r‖ ≤ M)
    (hH_lip : ∀ ζ ∈ Set.Icc a b, ‖H ζ (x ζ) - H ζ (u ζ)‖ ≤ L * ‖x ζ - u ζ‖)
    (hx_duh : ∀ τ ∈ Set.Icc a b,
      x τ = S.realOperator (τ - a) (x a) + ∫ ζ in a..τ, S.realOperator (τ - ζ) (H ζ (x ζ) + W ζ))
    (hu_duh : ∀ τ ∈ Set.Icc a b,
      u τ = S.realOperator (τ - a) (u a) + ∫ ζ in a..τ, S.realOperator (τ - ζ) (H ζ (u ζ) + W ζ))
    (hxa : x a = u a) :
    ∀ τ ∈ Set.Icc a b, x τ = u τ := by
  have hineq : ∀ τ ∈ Set.Icc a b,
      ‖x τ - u τ‖ ≤ 0 + (M * L) * ∫ ζ in a..τ, ‖x ζ - u ζ‖ := fun τ hτ ↦ by
    have h1 := norm_sub_le_add_integral_of_duhamel_sub hx_cont hu_cont hH_cont hM
      hS_bound hH_lip hx_duh hu_duh hW_cont hτ
    rwa [hxa, sub_self, norm_zero, mul_zero] at h1
  have hzero := norm_sub_le_mul_exp_of_integral_ineq hab le_rfl hM hL hx_cont hu_cont hineq
  intro τ hτ
  have hle := hzero τ hτ
  rw [zero_mul] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

private theorem eqOn_Icc_of_duhamel_ball [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {a c : ℝ} (hac : a ≤ c)
    {H : ℝ → X → X} {W x u : ℝ → X}
    (hx_cont : ContinuousOn x (Set.Icc a c)) (hu_cont : ContinuousOn u (Set.Icc a c))
    (hH_cont : ContinuousOn (Function.uncurry H) (Set.Icc a c ×ˢ Set.univ))
    (hW_cont : ContinuousOn W (Set.Icc a c))
    {M L r : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hS_bound : ∀ ρ ∈ Set.Icc 0 (c - a), ‖S.realOperator ρ‖ ≤ M)
    (hu_ball : ∀ ζ ∈ Set.Icc a c, ‖u ζ‖ < r)
    (hH_lip : ∀ ζ ∈ Set.Icc a c, ∀ x₁ ∈ Metric.ball (0 : X) r, ∀ x₂ ∈ Metric.ball (0 : X) r,
      ‖H ζ x₁ - H ζ x₂‖ ≤ L * ‖x₁ - x₂‖)
    (hx_duh : ∀ τ ∈ Set.Icc a c,
      x τ = S.realOperator (τ - a) (x a) + ∫ ζ in a..τ, S.realOperator (τ - ζ) (H ζ (x ζ) + W ζ))
    (hu_duh : ∀ τ ∈ Set.Icc a c,
      u τ = S.realOperator (τ - a) (u a) + ∫ ζ in a..τ, S.realOperator (τ - ζ) (H ζ (u ζ) + W ζ))
    (hxa : x a = u a) :
    ∀ τ ∈ Set.Icc a c, x τ = u τ := by
  let E : Set ℝ := {τ ∈ Set.Icc a c | ∀ ζ ∈ Set.Icc a τ, x ζ = u ζ}
  have ha_mem : a ∈ E := ⟨⟨le_rfl, hac⟩, fun ζ hζ ↦ by rw [le_antisymm hζ.2 hζ.1, hxa]⟩
  have hE_open_pt : ∀ τ₀ ∈ E, ∃ U₀ : Set ℝ, IsOpen U₀ ∧ τ₀ ∈ U₀ ∧ U₀ ∩ Set.Icc a c ⊆ E := by
    intro τ₀ hτ₀
    have hτ₀_icc : τ₀ ∈ Set.Icc a c := hτ₀.1
    have hτ₀_eq : x τ₀ = u τ₀ := hτ₀.2 τ₀ ⟨hτ₀_icc.1, le_rfl⟩
    have hxτ₀_lt : ‖x τ₀‖ < r := by rw [hτ₀_eq]; exact hu_ball τ₀ hτ₀_icc
    have hnhds : {τ | ‖x τ‖ < r} ∈ 𝓝[Set.Icc a c] τ₀ :=
      (hx_cont τ₀ hτ₀_icc).norm (Iio_mem_nhds hxτ₀_lt)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
    refine ⟨Metric.ball τ₀ δ, Metric.isOpen_ball, Metric.mem_ball_self hδ_pos, fun b hb ↦ ?_⟩
    have hab : a ≤ b := hb.2.1
    have hbc : b ≤ c := hb.2.2
    have hsub : Set.Icc a b ⊆ Set.Icc a c := Set.Icc_subset_Icc_right hbc
    have hx_ball_ab : ∀ ζ ∈ Set.Icc a b, ‖x ζ‖ < r := fun ζ hζ ↦ by
      by_cases hle : ζ ≤ τ₀
      · rw [hτ₀.2 ζ ⟨hζ.1, hle⟩]
        exact hu_ball ζ (hsub hζ)
      · push Not at hle
        have hb_lt : b - τ₀ < δ := by
          have hdist : |b - τ₀| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hb.1
          exact (le_abs_self _).trans_lt hdist
        have hζ_ball : ζ ∈ Metric.ball τ₀ δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hle)]
          linarith [hζ.2]
        exact hδ_sub ⟨hζ_ball, hsub hζ⟩
    have hlip_ab : ∀ ζ ∈ Set.Icc a b, ‖H ζ (x ζ) - H ζ (u ζ)‖ ≤ L * ‖x ζ - u ζ‖ := fun ζ hζ ↦ by
      have hxζ : x ζ ∈ Metric.ball (0 : X) r := by
        simpa [Metric.mem_ball, dist_zero_right] using hx_ball_ab ζ hζ
      have huζ : u ζ ∈ Metric.ball (0 : X) r := by
        simpa [Metric.mem_ball, dist_zero_right] using hu_ball ζ (hsub hζ)
      exact hH_lip ζ (hsub hζ) (x ζ) hxζ (u ζ) huζ
    refine ⟨hb.2, eqOn_Icc_of_duhamel_global S hab (hx_cont.mono hsub) (hu_cont.mono hsub)
      (hH_cont.mono (Set.prod_mono hsub Set.Subset.rfl)) (hW_cont.mono hsub) hM hL
      (fun ρ hρ ↦ hS_bound ρ ⟨hρ.1, hρ.2.trans (sub_le_sub_right hbc a)⟩)
      hlip_ab (fun τ hτ ↦ hx_duh τ (hsub hτ)) (fun τ hτ ↦ hu_duh τ (hsub hτ)) hxa⟩
  have hEc_open_pt : ∀ τ₀ ∈ Set.Icc a c \ E,
      ∃ V₀ : Set ℝ, IsOpen V₀ ∧ τ₀ ∈ V₀ ∧ V₀ ∩ Set.Icc a c ⊆ Set.Icc a c \ E := by
    intro τ₀ hτ₀
    have hnot : ¬ ∀ ζ ∈ Set.Icc a τ₀, x ζ = u ζ := fun h ↦ hτ₀.2 ⟨hτ₀.1, h⟩
    push Not at hnot
    obtain ⟨ζ, hζ_icc, hζ_ne⟩ := hnot
    rcases hζ_icc.2.eq_or_lt with rfl | hlt
    · have hnhds : {τ' | x τ' - u τ' ≠ 0} ∈ 𝓝[Set.Icc a c] ζ :=
        ((hx_cont ζ hτ₀.1).sub (hu_cont ζ hτ₀.1)) (isOpen_ne.mem_nhds (sub_ne_zero.mpr hζ_ne))
      obtain ⟨V₀, hV₀_open, hζ_V₀, hV₀_sub⟩ := mem_nhdsWithin.mp hnhds
      refine ⟨V₀, hV₀_open, hζ_V₀, fun τ' hτ' ↦ ⟨hτ'.2, fun hall ↦ ?_⟩⟩
      exact sub_ne_zero.mp (hV₀_sub hτ') (hall.2 τ' ⟨hτ'.2.1, le_rfl⟩)
    · refine ⟨Set.Ioi ζ, isOpen_Ioi, hlt, fun τ' hτ' ↦ ⟨hτ'.2, fun hall ↦ ?_⟩⟩
      exact hζ_ne (hall.2 ζ ⟨hζ_icc.1, hτ'.1.le⟩)
  choose U_pt hU_open hU_mem hU_sub using fun p : E ↦ hE_open_pt p.1 p.2
  choose V_pt hV_open hV_mem hV_sub using fun p : ↑(Set.Icc a c \ E) ↦ hEc_open_pt p.1 p.2
  let U : Set ℝ := ⋃ p : E, U_pt p
  let V : Set ℝ := ⋃ p : ↑(Set.Icc a c \ E), V_pt p
  have hU_isOpen : IsOpen U := isOpen_iUnion hU_open
  have hV_isOpen : IsOpen V := isOpen_iUnion hV_open
  have hU_inter : U ∩ Set.Icc a c = E := by
    ext τ
    simp only [U, Set.mem_inter_iff, Set.mem_iUnion]
    refine ⟨fun ⟨⟨p, hpU⟩, hτ_icc⟩ ↦ hU_sub p ⟨hpU, hτ_icc⟩, fun hτE ↦ ?_⟩
    exact ⟨⟨⟨τ, hτE⟩, hU_mem ⟨τ, hτE⟩⟩, hτE.1⟩
  have hV_inter : V ∩ Set.Icc a c = Set.Icc a c \ E := by
    ext τ
    simp only [V, Set.mem_inter_iff, Set.mem_iUnion]
    refine ⟨fun ⟨⟨p, hpV⟩, hτ_icc⟩ ↦ hV_sub p ⟨hpV, hτ_icc⟩, fun hτEc ↦ ?_⟩
    exact ⟨⟨⟨τ, hτEc⟩, hV_mem ⟨τ, hτEc⟩⟩, hτEc.1⟩
  let E_sub : Set (Set.Icc a c) := {y | (y : ℝ) ∈ E}
  have hE_sub_open : IsOpen E_sub := by
    refine isOpen_induced_iff.mpr ⟨U, hU_isOpen, ?_⟩
    ext y
    simp only [E_sub, Set.mem_preimage]
    refine ⟨fun hyU ↦ ?_, fun hyE ↦ ?_⟩
    · have hmem : (y : ℝ) ∈ U ∩ Set.Icc a c := ⟨hyU, y.2⟩
      rwa [hU_inter] at hmem
    · have hmem : (y : ℝ) ∈ E := hyE
      rw [← hU_inter] at hmem
      exact hmem.1
  have hE_sub_closed : IsClosed E_sub := by
    rw [← isOpen_compl_iff]
    refine isOpen_induced_iff.mpr ⟨V, hV_isOpen, ?_⟩
    ext y
    simp only [E_sub, Set.mem_preimage, Set.mem_compl_iff]
    refine ⟨fun hyV hyE ↦ ?_, fun hyNE ↦ ?_⟩
    · have hmem : (y : ℝ) ∈ V ∩ Set.Icc a c := ⟨hyV, y.2⟩
      rw [hV_inter] at hmem
      exact hmem.2 hyE
    · have hmem : (y : ℝ) ∈ Set.Icc a c \ E := ⟨y.2, hyNE⟩
      rw [← hV_inter] at hmem
      exact hmem.1
  have hpre : PreconnectedSpace (Set.Icc a c) := Subtype.preconnectedSpace isPreconnected_Icc
  have huniv : E_sub = Set.univ :=
    (isClopen_iff.mp ⟨hE_sub_closed, hE_sub_open⟩).resolve_left
      (Set.nonempty_iff_ne_empty.mp ⟨⟨a, ⟨le_rfl, hac⟩⟩, ha_mem⟩)
  intro τ hτ
  have hτE : τ ∈ E := by
    have hmem : (⟨τ, hτ⟩ : Set.Icc a c) ∈ E_sub := huniv ▸ Set.mem_univ _
    exact hmem
  exact hτE.2 τ ⟨hτ.1, le_rfl⟩

/-- **Uniqueness of classical impulsive mild solutions (global Lipschitz).** If `F` and `G` are
continuous and globally Lipschitz in the state variable on `[0, T₀]`, and `(W₁, W₂)` is piecewise
continuous, then any two mild solutions starting at `x₀` agree identically on `[0, T₀]`. -/
theorem eqOn_of_impulsiveMildSolution_global
    {S : StronglyContinuousSemigroup X} {F G : ℝ → X → X}
    {T₀ : ℝ} {p : ℕ} {s t : ℕ → ℝ} (hp : IsImpulsePartition T₀ p s t)
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc 0 T₀ ×ˢ Set.univ))
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.Icc 0 T₀ ×ˢ Set.univ))
    {W₁ W₂ : ℝ → X} (hW : IsPiecewiseContinuousControl p s t W₁ W₂)
    {L_F L_G : ℝ} (hLF_nonneg : 0 ≤ L_F) (hLG_nonneg : 0 ≤ L_G)
    (hF_lip : ∀ τ ∈ Set.Icc 0 T₀, ∀ x₁ x₂ : X, ‖F τ x₁ - F τ x₂‖ ≤ L_F * ‖x₁ - x₂‖)
    (hG_lip : ∀ τ ∈ Set.Icc 0 T₀, ∀ x₁ x₂ : X, ‖G τ x₁ - G τ x₂‖ ≤ L_G * ‖x₁ - x₂‖)
    {x₀ : X} {x u : ℝ → X}
    (hx : IsImpulsiveMildSolution S F G T₀ p s t W₁ W₂ x₀ x)
    (hu : IsImpulsiveMildSolution S F G T₀ p s t W₁ W₂ x₀ u) :
    ∀ τ ∈ Set.Icc 0 T₀, x τ = u τ := by
  rw [isImpulsiveMildSolution_iff] at hx hu
  rw [isPiecewiseContinuousControl_iff] at hW
  have : CompleteSpace X := hx.1
  obtain ⟨M, hM1, hM_bound⟩ := exists_norm_realOperator_le_on_Icc S hp.T₀_pos.le
  have hM_nonneg : 0 ≤ M := zero_le_one.trans hM1
  let g := impulseGridPoint s t
  have hstep : ∀ m ≤ 2 * p, x (g m) = u (g m) →
      ∀ τ ∈ Set.Icc (g m) (g (m + 1)), x τ = u τ := by
    intro m hm hxm
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk : k ≤ p := by omega
      have hgm : g (k + k) = s k := by
        simp only [g, show k + k = 2 * k by omega, impulseGridPoint_two_mul]
      have hgm1 : g (k + k + 1) = t (k + 1) := by
        simp only [g, show k + k + 1 = 2 * k + 1 by omega, impulseGridPoint_two_mul_add_one]
      rw [hgm] at hxm ⊢
      rw [hgm1]
      have hsub := hp.Icc_F_subset_Icc hk
      have hle := (hp.s_lt_t k hk).le
      exact eqOn_Icc_of_duhamel_global S hle
        (hx.2.1.mono hsub) (hu.2.1.mono hsub)
        (hF_cont.mono (Set.prod_mono hsub Set.Subset.rfl)) (hW.1 k hk)
        hM_nonneg hLF_nonneg
        (fun r hr ↦ hM_bound r ⟨hr.1, by
          linarith [hr.2, (hsub ⟨hle, le_rfl⟩).2, (hsub ⟨le_rfl, hle⟩).1]⟩)
        (fun ζ hζ ↦ hF_lip ζ (hsub hζ) (x ζ) (u ζ))
        (hx.2.2.2.1 k hk) (hu.2.2.2.1 k hk) hxm
    · have hk1 : 1 ≤ k + 1 := by omega
      have hkp : k + 1 ≤ p := by omega
      have hgm : g (2 * k + 1) = t (k + 1) := impulseGridPoint_two_mul_add_one s t k
      have hgm1 : g (2 * k + 1 + 1) = s (k + 1) := by
        simp only [g, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, impulseGridPoint_two_mul]
      rw [hgm] at hxm ⊢
      rw [hgm1]
      have hsub := hp.Icc_G_subset_Icc hk1 hkp
      have hle := (hp.t_lt_s (k + 1) hk1 hkp).le
      exact eqOn_Icc_of_duhamel_global S hle
        (hx.2.1.mono hsub) (hu.2.1.mono hsub)
        (hG_cont.mono (Set.prod_mono hsub Set.Subset.rfl)) (hW.2 (k + 1) hk1 hkp)
        hM_nonneg hLG_nonneg
        (fun r hr ↦ hM_bound r ⟨hr.1, by
          linarith [hr.2, (hsub ⟨hle, le_rfl⟩).2, (hsub ⟨le_rfl, hle⟩).1]⟩)
        (fun ζ hζ ↦ hG_lip ζ (hsub hζ) (x ζ) (u ζ))
        (hx.2.2.2.2 (k + 1) hk1 hkp) (hu.2.2.2.2 (k + 1) hk1 hkp) hxm
  have hind : ∀ m ≤ 2 * p, ∀ τ ∈ Set.Icc (g m) (g (m + 1)), x τ = u τ := by
    intro m
    induction m with
    | zero =>
      intro hm
      refine hstep 0 hm ?_
      have hg0 : g 0 = 0 := hp.impulseGridPoint_zero
      rw [hg0, hx.2.2.1, hu.2.2.1]
    | succ m ih =>
      intro hm
      have hm_le : m ≤ 2 * p := by omega
      have hprev := ih hm_le (g (m + 1)) ⟨(hp.impulseGridPoint_lt_succ hm_le).le, le_rfl⟩
      exact hstep (m + 1) hm hprev
  intro τ hτ
  obtain ⟨m, hm, hτm⟩ := hp.exists_mem_impulseGridInterval hτ
  exact hind m hm τ hτm

/-- **Uniqueness of classical impulsive mild solutions (local Lipschitz on balls).** If `F` and `G`
are continuous and Lipschitz on every ball `Metric.ball 0 r` (`r ≤ r₀`), and the reference mild
solution `u` stays strictly inside `Metric.ball 0 r₀` on `[0, T₀]`, then every mild solution `x`
with `x(0) = u(0)` agrees with `u` on `[0, T₀]`. -/
theorem eqOn_of_impulsiveMildSolution_ball
    {S : StronglyContinuousSemigroup X} {F G : ℝ → X → X}
    {T₀ : ℝ} {p : ℕ} {s t : ℕ → ℝ} (hp : IsImpulsePartition T₀ p s t)
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc 0 T₀ ×ˢ Set.univ))
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.Icc 0 T₀ ×ˢ Set.univ))
    {W₁ W₂ : ℝ → X} (hW : IsPiecewiseContinuousControl p s t W₁ W₂)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hF_loc : ∀ r, 0 < r → r ≤ r₀ → ∃ L_F, 0 ≤ L_F ∧
      ∀ τ ∈ Set.Icc 0 T₀, ∀ x₁ ∈ Metric.ball (0 : X) r, ∀ x₂ ∈ Metric.ball (0 : X) r,
        ‖F τ x₁ - F τ x₂‖ ≤ L_F * ‖x₁ - x₂‖)
    (hG_loc : ∀ r, 0 < r → r ≤ r₀ → ∃ L_G, 0 ≤ L_G ∧
      ∀ τ ∈ Set.Icc 0 T₀, ∀ x₁ ∈ Metric.ball (0 : X) r, ∀ x₂ ∈ Metric.ball (0 : X) r,
        ‖G τ x₁ - G τ x₂‖ ≤ L_G * ‖x₁ - x₂‖)
    {x₀ : X} {x u : ℝ → X}
    (hu_ball : ∀ τ ∈ Set.Icc 0 T₀, ‖u τ‖ < r₀)
    (hx : IsImpulsiveMildSolution S F G T₀ p s t W₁ W₂ x₀ x)
    (hu : IsImpulsiveMildSolution S F G T₀ p s t W₁ W₂ x₀ u) :
    ∀ τ ∈ Set.Icc 0 T₀, x τ = u τ := by
  rw [isImpulsiveMildSolution_iff] at hx hu
  rw [isPiecewiseContinuousControl_iff] at hW
  have : CompleteSpace X := hx.1
  obtain ⟨τ_max, hτ_max, hu_max⟩ := IsCompact.exists_isMaxOn isCompact_Icc
    ⟨(0 : ℝ), ⟨le_rfl, hp.T₀_pos.le⟩⟩ hu.2.1.norm
  let r : ℝ := (‖u τ_max‖ + r₀) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith [norm_nonneg (u τ_max), hr₀]
  have hr_le : r ≤ r₀ := by dsimp [r]; linarith [hu_ball τ_max hτ_max]
  have hu_lt_r : ∀ τ ∈ Set.Icc 0 T₀, ‖u τ‖ < r := fun τ hτ ↦ by
    have hle_max : ‖u τ‖ ≤ ‖u τ_max‖ := hu_max hτ
    dsimp [r]
    linarith [hle_max, hu_ball τ_max hτ_max]
  obtain ⟨L_F, hLF_nonneg, hF_lip⟩ := hF_loc r hr_pos hr_le
  obtain ⟨L_G, hLG_nonneg, hG_lip⟩ := hG_loc r hr_pos hr_le
  obtain ⟨M, hM1, hM_bound⟩ := exists_norm_realOperator_le_on_Icc S hp.T₀_pos.le
  have hM_nonneg : 0 ≤ M := zero_le_one.trans hM1
  let g := impulseGridPoint s t
  have hstep : ∀ m ≤ 2 * p, x (g m) = u (g m) →
      ∀ τ ∈ Set.Icc (g m) (g (m + 1)), x τ = u τ := by
    intro m hm hxm
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk : k ≤ p := by omega
      have hgm : g (k + k) = s k := by
        simp only [g, show k + k = 2 * k by omega, impulseGridPoint_two_mul]
      have hgm1 : g (k + k + 1) = t (k + 1) := by
        simp only [g, show k + k + 1 = 2 * k + 1 by omega, impulseGridPoint_two_mul_add_one]
      rw [hgm] at hxm ⊢
      rw [hgm1]
      have hsub := hp.Icc_F_subset_Icc hk
      have hle := (hp.s_lt_t k hk).le
      exact eqOn_Icc_of_duhamel_ball S hle
        (hx.2.1.mono hsub) (hu.2.1.mono hsub)
        (hF_cont.mono (Set.prod_mono hsub Set.Subset.rfl)) (hW.1 k hk)
        hM_nonneg hLF_nonneg
        (fun ρ hρ ↦ hM_bound ρ ⟨hρ.1, by
          linarith [hρ.2, (hsub ⟨hle, le_rfl⟩).2, (hsub ⟨le_rfl, hle⟩).1]⟩)
        (fun ζ hζ ↦ hu_lt_r ζ (hsub hζ))
        (fun ζ hζ x₁ hx₁ x₂ hx₂ ↦ hF_lip ζ (hsub hζ) x₁ hx₁ x₂ hx₂)
        (hx.2.2.2.1 k hk) (hu.2.2.2.1 k hk) hxm
    · have hk1 : 1 ≤ k + 1 := by omega
      have hkp : k + 1 ≤ p := by omega
      have hgm : g (2 * k + 1) = t (k + 1) := impulseGridPoint_two_mul_add_one s t k
      have hgm1 : g (2 * k + 1 + 1) = s (k + 1) := by
        simp only [g, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, impulseGridPoint_two_mul]
      rw [hgm] at hxm ⊢
      rw [hgm1]
      have hsub := hp.Icc_G_subset_Icc hk1 hkp
      have hle := (hp.t_lt_s (k + 1) hk1 hkp).le
      exact eqOn_Icc_of_duhamel_ball S hle
        (hx.2.1.mono hsub) (hu.2.1.mono hsub)
        (hG_cont.mono (Set.prod_mono hsub Set.Subset.rfl)) (hW.2 (k + 1) hk1 hkp)
        hM_nonneg hLG_nonneg
        (fun ρ hρ ↦ hM_bound ρ ⟨hρ.1, by
          linarith [hρ.2, (hsub ⟨hle, le_rfl⟩).2, (hsub ⟨le_rfl, hle⟩).1]⟩)
        (fun ζ hζ ↦ hu_lt_r ζ (hsub hζ))
        (fun ζ hζ x₁ hx₁ x₂ hx₂ ↦ hG_lip ζ (hsub hζ) x₁ hx₁ x₂ hx₂)
        (hx.2.2.2.2 (k + 1) hk1 hkp) (hu.2.2.2.2 (k + 1) hk1 hkp) hxm
  have hind : ∀ m ≤ 2 * p, ∀ τ ∈ Set.Icc (g m) (g (m + 1)), x τ = u τ := by
    intro m
    induction m with
    | zero =>
      intro hm
      refine hstep 0 hm ?_
      have hg0 : g 0 = 0 := hp.impulseGridPoint_zero
      rw [hg0, hx.2.2.1, hu.2.2.1]
    | succ m ih =>
      intro hm
      have hm_le : m ≤ 2 * p := by omega
      have hprev := ih hm_le (g (m + 1)) ⟨(hp.impulseGridPoint_lt_succ hm_le).le, le_rfl⟩
      exact hstep (m + 1) hm hprev
  intro τ hτ
  obtain ⟨m, hm, hτm⟩ := hp.exists_mem_impulseGridInterval hτ
  exact hind m hm τ hτm

/-- **Ball-restricted trajectory controllability with classical initial conditions.** Under a
`C₀`-semigroup `S` and continuous nonlinearities `F, G` locally Lipschitz on balls `Metric.ball 0 r`
(`r ≤ r₀`), every admissible trajectory `u` remaining in `Metric.ball 0 r₀` is uniquely realized
on `[0, T₀]` by its explicit feedback controls `(feedbackControl₁, feedbackControl₂)`. -/
theorem trajectoryControllableInBall_classical [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {F G : ℝ → X → X}
    {T₀ : ℝ} {p : ℕ} {s t : ℕ → ℝ} (hp : IsImpulsePartition T₀ p s t)
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc 0 T₀ ×ˢ Set.univ))
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.Icc 0 T₀ ×ˢ Set.univ))
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    {l_F l_G : ℝ → ℝ}
    (hlF_nonneg : ∀ r, 0 ≤ r → 0 ≤ l_F r)
    (hlG_nonneg : ∀ r, 0 ≤ r → 0 ≤ l_G r)
    (hF_lip : ∀ r ≤ r₀, ∀ τ ∈ Set.Icc 0 T₀, ∀ x₁ ∈ Metric.ball (0 : X) r,
      ∀ x₂ ∈ Metric.ball (0 : X) r, ‖F τ x₁ - F τ x₂‖ ≤ l_F r * ‖x₁ - x₂‖)
    (hG_lip : ∀ r ≤ r₀, ∀ τ ∈ Set.Icc 0 T₀, ∀ x₁ ∈ Metric.ball (0 : X) r,
      ∀ x₂ ∈ Metric.ball (0 : X) r, ‖G τ x₁ - G τ x₂‖ ≤ l_G r * ‖x₁ - x₂‖) :
    IsTrajectoryControllableInBall S F G T₀ p s t r₀ := by
  rw [isTrajectoryControllableInBall_iff]
  intro x₀ x₁ u hu hu_ball
  let W₁ := feedbackControl₁ S F p s t u
  let W₂ := feedbackControl₂ S G p s t u
  have hW : IsPiecewiseContinuousControl p s t W₁ W₂ :=
    isPiecewiseContinuousControl_feedback hp hF_cont hG_cont hu
  have hu_sol : IsImpulsiveMildSolution S F G T₀ p s t W₁ W₂ x₀ u :=
    isImpulsiveMildSolution_feedback hp hF_cont hG_cont hu
  exact ⟨W₁, W₂, hW, hu_sol, fun x hx ↦
    eqOn_of_impulsiveMildSolution_ball hp hF_cont hG_cont hW hr₀
      (fun r hr_pos hr_le ↦ ⟨l_F r, hlF_nonneg r hr_pos.le, hF_lip r hr_le⟩)
      (fun r hr_pos hr_le ↦ ⟨l_G r, hlG_nonneg r hr_pos.le, hG_lip r hr_le⟩)
      hu_ball hx hu_sol⟩

/-- **Global trajectory controllability with classical initial conditions.** When `F` and `G` are
continuous and globally Lipschitz in the state variable on `[0, T₀]`, the classical impulsive
evolution system is trajectory controllable on `[0, T₀]`. -/
theorem trajectoryControllable_classical [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {F G : ℝ → X → X}
    {T₀ : ℝ} {p : ℕ} {s t : ℕ → ℝ} (hp : IsImpulsePartition T₀ p s t)
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc 0 T₀ ×ˢ Set.univ))
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.Icc 0 T₀ ×ˢ Set.univ))
    {L_F L_G : ℝ} (hLF_nonneg : 0 ≤ L_F) (hLG_nonneg : 0 ≤ L_G)
    (hF_lip : ∀ τ ∈ Set.Icc 0 T₀, ∀ x₁ x₂ : X, ‖F τ x₁ - F τ x₂‖ ≤ L_F * ‖x₁ - x₂‖)
    (hG_lip : ∀ τ ∈ Set.Icc 0 T₀, ∀ x₁ x₂ : X, ‖G τ x₁ - G τ x₂‖ ≤ L_G * ‖x₁ - x₂‖) :
    IsTrajectoryControllable S F G T₀ p s t := by
  rw [isTrajectoryControllable_iff]
  intro x₀ x₁ u hu
  let W₁ := feedbackControl₁ S F p s t u
  let W₂ := feedbackControl₂ S G p s t u
  have hW : IsPiecewiseContinuousControl p s t W₁ W₂ :=
    isPiecewiseContinuousControl_feedback hp hF_cont hG_cont hu
  have hu_sol : IsImpulsiveMildSolution S F G T₀ p s t W₁ W₂ x₀ u :=
    isImpulsiveMildSolution_feedback hp hF_cont hG_cont hu
  exact ⟨W₁, W₂, hW, hu_sol, fun x hx ↦
    eqOn_of_impulsiveMildSolution_global hp hF_cont hG_cont hW hLF_nonneg hLG_nonneg
      hF_lip hG_lip hx hu_sol⟩

/-- **Ball-restricted complete controllability with classical initial conditions.** Under local
Lipschitz bounds on balls `Metric.ball 0 r` (`r ≤ r₀`), the classical impulsive evolution system is
completely controllable on `Metric.ball 0 r₀ ∩ S.domain`. -/
theorem completelyControllableInBall_classical [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {F G : ℝ → X → X}
    {T₀ : ℝ} {p : ℕ} {s t : ℕ → ℝ} (hp : IsImpulsePartition T₀ p s t)
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc 0 T₀ ×ˢ Set.univ))
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.Icc 0 T₀ ×ˢ Set.univ))
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    {l_F l_G : ℝ → ℝ}
    (hlF_nonneg : ∀ r, 0 ≤ r → 0 ≤ l_F r)
    (hlG_nonneg : ∀ r, 0 ≤ r → 0 ≤ l_G r)
    (hF_lip : ∀ r ≤ r₀, ∀ τ ∈ Set.Icc 0 T₀, ∀ x₁ ∈ Metric.ball (0 : X) r,
      ∀ x₂ ∈ Metric.ball (0 : X) r, ‖F τ x₁ - F τ x₂‖ ≤ l_F r * ‖x₁ - x₂‖)
    (hG_lip : ∀ r ≤ r₀, ∀ τ ∈ Set.Icc 0 T₀, ∀ x₁ ∈ Metric.ball (0 : X) r,
      ∀ x₂ ∈ Metric.ball (0 : X) r, ‖G τ x₁ - G τ x₂‖ ≤ l_G r * ‖x₁ - x₂‖) :
    IsCompletelyControllable S F G T₀ p s t (Metric.ball (0 : X) r₀ ∩ S.domain) :=
  completelyControllable_of_trajectoryControllableInBall S hp
    (trajectoryControllableInBall_classical S hp hF_cont hG_cont hr₀ hlF_nonneg hlG_nonneg
      hF_lip hG_lip)

/-- **Complete controllability with classical initial conditions.** Under global Lipschitz
nonlinearities `F` and `G` on `[0, T₀]`, the classical impulsive evolution system is completely
controllable on `S.domain`. -/
theorem completelyControllable_classical [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) {F G : ℝ → X → X}
    {T₀ : ℝ} {p : ℕ} {s t : ℕ → ℝ} (hp : IsImpulsePartition T₀ p s t)
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc 0 T₀ ×ˢ Set.univ))
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.Icc 0 T₀ ×ˢ Set.univ))
    {L_F L_G : ℝ} (hLF_nonneg : 0 ≤ L_F) (hLG_nonneg : 0 ≤ L_G)
    (hF_lip : ∀ τ ∈ Set.Icc 0 T₀, ∀ x₁ x₂ : X, ‖F τ x₁ - F τ x₂‖ ≤ L_F * ‖x₁ - x₂‖)
    (hG_lip : ∀ τ ∈ Set.Icc 0 T₀, ∀ x₁ x₂ : X, ‖G τ x₁ - G τ x₂‖ ≤ L_G * ‖x₁ - x₂‖) :
    IsCompletelyControllable S F G T₀ p s t S.domain :=
  completelyControllable_of_trajectoryControllable S hp
    (trajectoryControllable_classical S hp hF_cont hG_cont hLF_nonneg hLG_nonneg hF_lip hG_lip)

end ClassicalControllability

end Papers.arxiv_2202_06267
