module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Huy, Peter E. Kloeden, Christian
   Pötzsche, "Forward and Pullback Dynamics of Nonautonomous Integrodifference Equations: Basic
   Constructions", arXiv:2205.05556 (v1), https://arxiv.org/abs/2205.05556, DOI:
   https://doi.org/10.1007/s10884-020-09887-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05556.ForwardLimitSets

/-!
# Asymptotically Autonomous Difference Equations: Limit Sets and Beverton–Holt Dynamics

Formalization of the metric-space theory and Beverton–Holt example of Subsection 4.2
("Asymptotically autonomous difference equations", Theorem 4.11 and Example 4.12) of
`arXiv:2205.05556v1` under standard Lean axioms on canonical `Mathlib` and `PaperLib` carriers.
The Banach-space linear and semilinear criteria (Theorems 4.13 and 4.14) are formalized in
`AsymptoticallyAutonomousBanach.lean`.

## Main declarations

* Uniform trajectory convergence bridges:
  `tendsto_sSup_dist_of_tendsto_biSup_edist`,
  `tendsto_biSup_edist_iff_tendsto_sSup_dist`,
  `tendsto_biSup_edist_of_eventually_le`.
* Forward limit sets under asymptotic autonomy:
  `isForwardAsymptoticallyCompactWith_of_asymptoticallyAutonomous`,
  `forwardFibreLimitSet_eq_of_asymptoticallyAutonomous`,
  `forwardOmegaMinus_eq_of_asymptoticallyAutonomous`,
  `forwardOmegaPlus_eq_of_asymptoticallyAutonomous`,
  `asymptoticallyAutonomous_forwardLimitSets_eq`.
* Nonautonomous Beverton–Holt equation:
  `bevertonHoltMap`, `asyBevertonHoltRhs`, `genSol_asyBevertonHoltRhs`,
  `iterate_bevertonHoltMap`, `tendsto_asyBevertonHolt_head_zero`,
  `tendsto_genSol_asyBevertonHoltRhs_uniform_Ici`,
  `tendsto_bevertonHoltMap_iterate_uniform`, `tendsto_asyBevertonHoltRhs_uniform`,
  `tendsto_asyBevertonHoltSum_poly`, `tendsto_asyBevertonHoltRhs_poly_natZeroInterval`.

## Source correspondence

* `ForwardPullbackDynamics.tex` (Section 4.2, L739–846):
  Theorem 4.11 (, , L750–814; proved without assuming forward
  absorption of $\mathbb{I} \times A$) and Example 4.12 (, ,
  L817–845).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2205_05556

open Set Filter Topology Bornology
open scoped NNReal ENNReal

/-! ### Uniform trajectory convergence bridges (`edist` supremum vs. real `sSup`) -/

section UniformConvergenceBridges

variable {X : Type*} [PseudoMetricSpace X]

/-- General bridge: if `⨆ a ∈ A, edist (g₁ s a) (g₂ s a) → 0`, then the real supremum
`sSup ((fun a ↦ dist (g₁ s a) (g₂ s a)) '' A)` converges to `0`. -/
lemma tendsto_sSup_dist_of_tendsto_biSup_edist_fn {g₁ g₂ : ℕ → X → X} {A : Set X}
    (h : Tendsto (fun s : ℕ ↦ ⨆ a ∈ A, edist (g₁ s a) (g₂ s a)) atTop (𝓝 0)) :
    Tendsto (fun s : ℕ ↦ sSup ((fun a ↦ dist (g₁ s a) (g₂ s a)) '' A)) atTop (𝓝 0) := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp [Real.sSup_empty]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp h) (ENNReal.ofReal (ε / 2))
    (ENNReal.ofReal_pos.mpr (by linarith))
  refine ⟨N, fun s hs ↦ ?_⟩
  have hle : ∀ a ∈ A, dist (g₁ s a) (g₂ s a) ≤ ε / 2 := fun a ha ↦ by
    have hed : edist (g₁ s a) (g₂ s a) ≤ ENNReal.ofReal (ε / 2) :=
      (le_biSup (fun b ↦ edist (g₁ s b) (g₂ s b)) ha).trans (hN s hs)
    rw [edist_dist] at hed
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hed
  have hnonneg : 0 ≤ sSup ((fun a ↦ dist (g₁ s a) (g₂ s a)) '' A) :=
    Real.sSup_nonneg (by rintro _ ⟨a, _, rfl⟩; exact dist_nonneg)
  have hsup_le : sSup ((fun a ↦ dist (g₁ s a) (g₂ s a)) '' A) ≤ ε / 2 :=
    csSup_le (hAne.image _) (by rintro _ ⟨a, ha, rfl⟩; exact hle a ha)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

/-- Extended uniform trajectory convergence on `A` implies convergence of the real supremum
`sSup ((fun a ↦ dist (genSol F (τ + s) τ a) (f^[s] a)) '' A)` to `0`. -/
lemma tendsto_sSup_dist_of_tendsto_biSup_edist {F : ℤ → X → X} {f : X → X} {A : Set X} {τ : ℤ}
    (h : Tendsto (fun s : ℕ ↦ ⨆ a ∈ A, edist (genSol F (τ + s) τ a) (f^[s] a)) atTop (𝓝 0)) :
    Tendsto (fun s : ℕ ↦ sSup ((fun a ↦ dist (genSol F (τ + s) τ a) (f^[s] a)) '' A))
      atTop (𝓝 0) :=
  tendsto_sSup_dist_of_tendsto_biSup_edist_fn h

/-- When the distance differences on `A` are eventually bounded above, convergence of
`⨆ a ∈ A, edist (genSol F (τ + s) τ a) (f^[s] a)` to `0` is equivalent to real `sSup` convergence
to `0`. -/
lemma tendsto_biSup_edist_iff_tendsto_sSup_dist {F : ℤ → X → X} {f : X → X} {A : Set X} {τ : ℤ}
    (hBdd : ∀ᶠ s : ℕ in atTop, BddAbove ((fun a ↦ dist (genSol F (τ + s) τ a) (f^[s] a)) '' A)) :
    Tendsto (fun s : ℕ ↦ ⨆ a ∈ A, edist (genSol F (τ + s) τ a) (f^[s] a)) atTop (𝓝 0) ↔
      Tendsto (fun s : ℕ ↦ sSup ((fun a ↦ dist (genSol F (τ + s) τ a) (f^[s] a)) '' A))
        atTop (𝓝 0) := by
  refine ⟨tendsto_sSup_dist_of_tendsto_biSup_edist, fun h ↦ ?_⟩
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  let δ : ℝ := (min ε 1).toReal / 2
  have hmin_pos : 0 < min ε 1 := lt_min hε zero_lt_one
  have hmin_ne_top : min ε 1 ≠ ⊤ := ((min_le_right ε 1).trans_lt ENNReal.one_lt_top).ne
  have hδ : 0 < δ := half_pos (ENNReal.toReal_pos hmin_pos.ne' hmin_ne_top)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hBdd
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp h) δ hδ
  refine ⟨max N₁ N₂, fun s hs ↦ ?_⟩
  have hsup_lt : sSup ((fun a ↦ dist (genSol F (τ + s) τ a) (f^[s] a)) '' A) < δ := by
    have hd := hN₂ s ((le_max_right N₁ N₂).trans hs)
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans_lt hd
  have hbiSup : (⨆ a ∈ A, edist (genSol F (τ + s) τ a) (f^[s] a)) ≤ ENNReal.ofReal δ := by
    refine iSup₂_le fun a ha ↦ ?_
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal
      ((le_csSup (hN₁ s ((le_max_left N₁ N₂).trans hs)) ⟨a, ha, rfl⟩).trans hsup_lt.le)
  have h1 : ENNReal.ofReal δ ≤ min ε 1 := by
    have h2 : ENNReal.ofReal δ ≤ ENNReal.ofReal (min ε 1).toReal :=
      ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)
    rwa [ENNReal.ofReal_toReal hmin_ne_top] at h2
  exact hbiSup.trans (h1.trans (min_le_left ε 1))

/-- Pointwise real-bound criterion for uniform trajectory convergence: if `B s → 0` eventually
majorizes `dist (genSol F (τ + s) τ a) (f^[s] a)` for all `a ∈ A`, then
`⨆ a ∈ A, edist (genSol F (τ + s) τ a) (f^[s] a) → 0`. -/
lemma tendsto_biSup_edist_of_eventually_le {F : ℤ → X → X} {f : X → X} {A : Set X} {τ : ℤ}
    {B : ℕ → ℝ} (hB_lim : Tendsto B atTop (𝓝 0))
    (hBound : ∀ᶠ s : ℕ in atTop, ∀ a ∈ A, dist (genSol F (τ + s) τ a) (f^[s] a) ≤ B s) :
    Tendsto (fun s : ℕ ↦ ⨆ a ∈ A, edist (genSol F (τ + s) τ a) (f^[s] a)) atTop (𝓝 0) := by
  have hOf : Tendsto (fun s : ℕ ↦ ENNReal.ofReal (B s)) atTop (𝓝 0) :=
    ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp hB_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hOf
    (Filter.Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hBound] with s hs
  refine iSup₂_le fun a ha ↦ ?_
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (hs a ha)

end UniformConvergenceBridges

/-! ### Theorem 4.11: Forward limit sets of asymptotically autonomous difference equations -/

section Theorem411

private lemma iterate_image_eq_of_image_eq {X : Type*} {f : X → X} {S : Set X}
    (hInv : f '' S = S) (s : ℕ) : f^[s] '' S = S := by
  induction s with
  | zero => simp
  | succ s ih => rw [Function.iterate_succ', Set.image_comp, ih, hInv]

/-- If `A` is an autonomous absorbing set for `f` on `U`, `Astar` is a global attractor for `f` on
`U`, and nonautonomous trajectories from `A` converge uniformly to iterates of `f`, then `F` is
`(I ×ˢ A)`-asymptotically compact with `Astar`. -/
theorem isForwardAsymptoticallyCompactWith_of_asymptoticallyAutonomous
    {X : Type*} [PseudoMetricSpace X] {I : Set ℤ} {U : Set X} {F : ℤ → X → X} {f : X → X}
    {A Astar : Set X} (hAbsA : IsAutonomousAbsorbingOn U f A)
    (hAttr : IsGlobalAttractorOn U f Astar)
    (hAsy : ∀ τ ∈ I,
      Tendsto (fun s : ℕ ↦ ⨆ a ∈ A, edist (genSol F (τ + s) τ a) (f^[s] a)) atTop (𝓝 0)) :
    IsForwardAsymptoticallyCompactWith I U F (I ×ˢ A) Astar := by
  rcases isAutonomousAbsorbingOn_iff.mp hAbsA with ⟨hAU, hAbdd, _⟩
  rcases isGlobalAttractorOn_iff.mp hAttr with ⟨hAstarU, _, hAstarComp, _, hAttrBdd⟩
  refine isForwardAsymptoticallyCompactWith_iff.mpr ⟨hAstarU, hAstarComp, fun τ hτ ↦ ?_⟩
  rw [forwardAttractsFrom_iff, nonautFibre_prod hτ]
  have h1 : ∀ s : ℕ,
      Metric.hausdorffESemidist (genSol F (τ + s) τ '' A) (f^[s] '' A) ≤
        ⨆ a ∈ A, edist (genSol F (τ + s) τ a) (f^[s] a) := fun s ↦ by
    refine Metric.hausdorffESemidist_le_iff.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    exact (Metric.infEDist_le_edist_of_mem (mem_image_of_mem _ ha)).trans
      (le_biSup (fun b ↦ edist (genSol F (τ + s) τ b) (f^[s] b)) ha)
  have hSum0 : Tendsto (fun s : ℕ ↦
      (⨆ a ∈ A, edist (genSol F (τ + s) τ a) (f^[s] a)) +
        Metric.hausdorffESemidist (f^[s] '' A) Astar) atTop (𝓝 0) := by
    simpa using (hAsy τ hτ).add (hAttrBdd A hAU hAbdd)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum0 (fun _ ↦ bot_le)
    fun s ↦ (Metric.hausdorffESemidist_triangle _ (f^[s] '' A) _).trans
      (add_le_add (h1 s) le_rfl)

/-- Under uniform trajectory convergence on an autonomous absorbing set `A ⊆ U` containing the
global attractor `Astar` of `f`, every forward limit fibre `forwardFibreLimitSet F (I ×ˢ A) τ`
for `τ ∈ I` equals `Astar`. -/
theorem forwardFibreLimitSet_eq_of_asymptoticallyAutonomous
    {X : Type*} [MetricSpace X] {I : Set ℤ} {U : Set X} {F : ℤ → X → X} {f : X → X}
    {A Astar : Set X} (hAbsA : IsAutonomousAbsorbingOn U f A)
    (hAttr : IsGlobalAttractorOn U f Astar) (hSub : Astar ⊆ A)
    (hAsy : ∀ τ ∈ I,
      Tendsto (fun s : ℕ ↦ ⨆ a ∈ A, edist (genSol F (τ + s) τ a) (f^[s] a)) atTop (𝓝 0))
    {τ : ℤ} (hτ : τ ∈ I) :
    forwardFibreLimitSet F (I ×ˢ A) τ = Astar := by
  rcases isGlobalAttractorOn_iff.mp hAttr with ⟨_, _, _, hAstarInv, _⟩
  have hAC := isForwardAsymptoticallyCompactWith_of_asymptoticallyAutonomous hAbsA hAttr hAsy
  refine Subset.antisymm (forwardFibreLimitSet_subset hAC hτ) ?_
  rw [← (isClosed_forwardFibreLimitSet F (I ×ˢ A) τ).hausdorffESemidist_eq_zero_iff]
  have hTerm1 : ∀ s : ℕ,
      Metric.hausdorffESemidist Astar (genSol F (τ + s) τ '' Astar) ≤
        ⨆ a ∈ A, edist (genSol F (τ + s) τ a) (f^[s] a) := fun s ↦ by
    refine Metric.hausdorffESemidist_le_iff.mpr fun x hx ↦ ?_
    rw [← iterate_image_eq_of_image_eq hAstarInv s] at hx
    rcases hx with ⟨a, haStar, rfl⟩
    exact (Metric.infEDist_le_edist_of_mem (mem_image_of_mem _ haStar)).trans
      (edist_comm (f^[s] a) (genSol F (τ + s) τ a) ▸
        le_biSup (fun b ↦ edist (genSol F (τ + s) τ b) (f^[s] b)) (hSub haStar))
  have hTerm2 : ∀ s : ℕ,
      Metric.hausdorffESemidist (genSol F (τ + s) τ '' Astar)
          (forwardFibreLimitSet F (I ×ˢ A) τ) ≤
        Metric.hausdorffESemidist (genSol F (τ + s) τ '' nonautFibre (I ×ˢ A) τ)
          (forwardFibreLimitSet F (I ×ˢ A) τ) := fun s ↦ by
    refine Metric.hausdorffESemidist_mono_left ?_
    rw [nonautFibre_prod hτ]
    exact image_mono hSub
  have hLim2 := forwardAttractsFrom_iff.mp (forwardAttractsFrom_forwardFibreLimitSet hAC hτ)
  have hLimSum : Tendsto (fun s : ℕ ↦
      (⨆ a ∈ A, edist (genSol F (τ + s) τ a) (f^[s] a)) +
        Metric.hausdorffESemidist (genSol F (τ + s) τ '' nonautFibre (I ×ˢ A) τ)
          (forwardFibreLimitSet F (I ×ˢ A) τ)) atTop (𝓝 0) := by
    simpa using (hAsy τ hτ).add hLim2
  have hConst0 : Tendsto (fun _ : ℕ ↦
      Metric.hausdorffESemidist Astar (forwardFibreLimitSet F (I ×ˢ A) τ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLimSum (fun _ ↦ bot_le)
      fun s ↦ (Metric.hausdorffESemidist_triangle _ (genSol F (τ + (s : ℤ)) τ '' Astar) _).trans
        (add_le_add (hTerm1 s) (hTerm2 s))
  exact tendsto_nhds_unique tendsto_const_nhds hConst0

/-- On a discrete interval `I`, under uniform trajectory convergence on an autonomous absorbing
set `A ⊆ U` containing the global attractor `Astar` of `f`,
`forwardOmegaMinus I F (I ×ˢ A) = Astar`. -/
theorem forwardOmegaMinus_eq_of_asymptoticallyAutonomous
    {X : Type*} [MetricSpace X] {I : Set ℤ} {U : Set X} {F : ℤ → X → X} {f : X → X}
    {A Astar : Set X} (hI : IsDiscreteInterval I) (hAbsA : IsAutonomousAbsorbingOn U f A)
    (hAttr : IsGlobalAttractorOn U f Astar) (hSub : Astar ⊆ A)
    (hAsy : ∀ τ ∈ I,
      Tendsto (fun s : ℕ ↦ ⨆ a ∈ A, edist (genSol F (τ + s) τ a) (f^[s] a)) atTop (𝓝 0)) :
    forwardOmegaMinus I F (I ×ˢ A) = Astar := by
  obtain ⟨τ₀, hτ₀⟩ := (isDiscreteInterval_iff.mp hI).1
  rw [forwardOmegaMinus_def]
  ext v; simp only [mem_iInter]
  refine ⟨fun hv ↦ ?_, fun hv τ hτ ↦ ?_⟩
  · have h0 := hv τ₀ hτ₀
    rwa [forwardFibreLimitSet_eq_of_asymptoticallyAutonomous hAbsA hAttr hSub hAsy hτ₀] at h0
  · rwa [forwardFibreLimitSet_eq_of_asymptoticallyAutonomous hAbsA hAttr hSub hAsy hτ]

/-- On a discrete interval `I`, under uniform trajectory convergence on an autonomous absorbing
set `A ⊆ U` containing the global attractor `Astar` of `f`,
`forwardOmegaPlus I F (I ×ˢ A) = Astar`. -/
theorem forwardOmegaPlus_eq_of_asymptoticallyAutonomous
    {X : Type*} [MetricSpace X] {I : Set ℤ} {U : Set X} {F : ℤ → X → X} {f : X → X}
    {A Astar : Set X} (hI : IsDiscreteInterval I) (hAbsA : IsAutonomousAbsorbingOn U f A)
    (hAttr : IsGlobalAttractorOn U f Astar) (hSub : Astar ⊆ A)
    (hAsy : ∀ τ ∈ I,
      Tendsto (fun s : ℕ ↦ ⨆ a ∈ A, edist (genSol F (τ + s) τ a) (f^[s] a)) atTop (𝓝 0)) :
    forwardOmegaPlus I F (I ×ˢ A) = Astar := by
  obtain ⟨τ₀, hτ₀⟩ := (isDiscreteInterval_iff.mp hI).1
  rw [forwardOmegaPlus_def]
  have hUnion : (⋃ τ ∈ I, forwardFibreLimitSet F (I ×ˢ A) τ) = Astar := by
    ext v; simp only [mem_iUnion, exists_prop]
    exact ⟨fun ⟨τ, hτ, hv⟩ ↦ by
        rwa [forwardFibreLimitSet_eq_of_asymptoticallyAutonomous hAbsA hAttr hSub hAsy hτ] at hv,
      fun hv ↦ ⟨τ₀, hτ₀, by
        rwa [forwardFibreLimitSet_eq_of_asymptoticallyAutonomous hAbsA hAttr hSub hAsy hτ₀]⟩⟩
  rw [hUnion, (isGlobalAttractorOn_iff.mp hAttr).2.2.1.isClosed.closure_eq]

/-- On a discrete interval `I`, under uniform trajectory convergence on an autonomous absorbing
set `A ⊆ U` containing the global attractor `Astar` of `f`, $\Omega_{I \times A}(\tau) = A^\ast$
for all $\tau \in I$ and $\omega_{I \times A}^- = \omega_{I \times A}^+ = A^\ast$. -/
theorem asymptoticallyAutonomous_forwardLimitSets_eq
    {X : Type*} [MetricSpace X] {I : Set ℤ} {U : Set X} {F : ℤ → X → X} {f : X → X}
    {A Astar : Set X} (hI : IsDiscreteInterval I) (hAbsA : IsAutonomousAbsorbingOn U f A)
    (hAttr : IsGlobalAttractorOn U f Astar) (hSub : Astar ⊆ A)
    (hAsy : ∀ τ ∈ I,
      Tendsto (fun s : ℕ ↦ ⨆ a ∈ A, edist (genSol F (τ + s) τ a) (f^[s] a)) atTop (𝓝 0)) :
    (∀ τ ∈ I, forwardFibreLimitSet F (I ×ˢ A) τ = Astar) ∧
      forwardOmegaMinus I F (I ×ˢ A) = Astar ∧
      forwardOmegaPlus I F (I ×ˢ A) = Astar :=
  ⟨fun _ hτ ↦ forwardFibreLimitSet_eq_of_asymptoticallyAutonomous hAbsA hAttr hSub hAsy hτ,
    forwardOmegaMinus_eq_of_asymptoticallyAutonomous hI hAbsA hAttr hSub hAsy,
    forwardOmegaPlus_eq_of_asymptoticallyAutonomous hI hAbsA hAttr hSub hAsy⟩

end Theorem411

/-! ### Example 4.12: Nonautonomous Beverton–Holt equation -/

section Example412

/-- Autonomous Beverton–Holt right-hand side $v \mapsto \frac{\alpha v}{1 + v}$. -/
noncomputable def bevertonHoltMap (α : ℝ) (v : ℝ) : ℝ :=
  α * v / (1 + v)

lemma bevertonHoltMap_def (α : ℝ) :
    bevertonHoltMap α = fun v ↦ α * v / (1 + v) := by rfl

@[simp]
lemma bevertonHoltMap_apply (α : ℝ) (v : ℝ) :
    bevertonHoltMap α v = α * v / (1 + v) := by rfl

/-- Asymptotically autonomous Beverton–Holt right-hand side
$v \mapsto \frac{(f_{t+1} / f_t) \alpha v}{1 + v}$. -/
noncomputable def asyBevertonHoltRhs (α : ℝ) (fSeq : ℤ → ℝ) (t : ℤ) (v : ℝ) : ℝ :=
  ((fSeq (t + 1) / fSeq t) * α) * v / (1 + v)

lemma asyBevertonHoltRhs_def (α : ℝ) (fSeq : ℤ → ℝ) :
    asyBevertonHoltRhs α fSeq = fun t v ↦ ((fSeq (t + 1) / fSeq t) * α) * v / (1 + v) := by rfl

@[simp]
lemma asyBevertonHoltRhs_apply (α : ℝ) (fSeq : ℤ → ℝ) (t : ℤ) (v : ℝ) :
    asyBevertonHoltRhs α fSeq t v = ((fSeq (t + 1) / fSeq t) * α) * v / (1 + v) := by rfl

private noncomputable def bhSum (α : ℝ) (fSeq : ℤ → ℝ) (τ : ℤ) (t : ℕ) : ℝ :=
  ∑ s ∈ Finset.range t, (fSeq (τ + s) / fSeq (τ + t)) * α ^ ((s : ℤ) - (t : ℤ))

private noncomputable def bhDenom (α : ℝ) (fSeq : ℤ → ℝ) (τ : ℤ) (t : ℕ) (a : ℝ) : ℝ :=
  ((α - 1) / α ^ t) * (fSeq τ / fSeq (τ + t)) + (α - 1) * a * bhSum α fSeq τ t

private lemma bhDenom_pos {α : ℝ} (hα : 1 < α) {I : Set ℤ} (hI : IsDiscreteInterval I)
    (htop : IsUnboundedAbove I) {fSeq : ℤ → ℝ} (hf : ∀ s ∈ I, 0 < fSeq s)
    {τ : ℤ} (hτ : τ ∈ I) (t : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    0 < bhDenom α fSeq τ t a := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hfτ : 0 < fSeq τ := hf τ hτ
  have hft : 0 < fSeq (τ + t) := hf _ (hI.add_nat_mem htop hτ t)
  have hSum_nonneg : 0 ≤ bhSum α fSeq τ t := Finset.sum_nonneg fun s _ ↦
    mul_nonneg (div_nonneg (hf _ (hI.add_nat_mem htop hτ s)).le hft.le) (zpow_nonneg hα0.le _)
  exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (mul_nonneg hα1.le ha) hSum_nonneg)

/-- Closed-form general solution of `asyBevertonHoltRhs α fSeq` for `α > 1` and positive `fSeq` on
a discrete interval `I` unbounded above, starting from `a ≥ 0` at `τ ∈ I`. -/
theorem genSol_asyBevertonHoltRhs {α : ℝ} (hα : 1 < α) {I : Set ℤ} (hI : IsDiscreteInterval I)
    (htop : IsUnboundedAbove I) {fSeq : ℤ → ℝ} (hf : ∀ s ∈ I, 0 < fSeq s)
    {τ : ℤ} (hτ : τ ∈ I) (t : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    genSol (asyBevertonHoltRhs α fSeq) (τ + t) τ a =
      (α - 1) * a /
        (((α - 1) / α ^ t) * (fSeq τ / fSeq (τ + t)) +
          (α - 1) * a * ∑ s ∈ Finset.range t,
            (fSeq (τ + s) / fSeq (τ + t)) * α ^ ((s : ℤ) - (t : ℤ))) := by
  change genSol (asyBevertonHoltRhs α fSeq) (τ + t) τ a = (α - 1) * a / bhDenom α fSeq τ t a
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  induction t with
  | zero =>
    have hfτ : fSeq τ ≠ 0 := (hf τ hτ).ne'
    simp [bhDenom, bhSum, div_self hfτ, mul_div_cancel_left₀ a hα1.ne']
  | succ t ih =>
    have hft : fSeq (τ + t) ≠ 0 := (hf _ (hI.add_nat_mem htop hτ t)).ne'
    have hft1 : fSeq (τ + ((t + 1 : ℕ) : ℤ)) ≠ 0 := (hf _ (hI.add_nat_mem htop hτ (t + 1))).ne'
    have hDt_pos : 0 < bhDenom α fSeq τ t a := bhDenom_pos hα hI htop hf hτ t ha
    have hDt : bhDenom α fSeq τ t a ≠ 0 := hDt_pos.ne'
    have hSumStep : bhSum α fSeq τ (t + 1) =
        (fSeq (τ + t) / fSeq (τ + ((t + 1 : ℕ) : ℤ)) * α⁻¹) * (bhSum α fSeq τ t + 1) := by
      rw [bhSum, bhSum, Finset.sum_range_succ, mul_add, mul_one, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hexp : (s : ℤ) - ((t + 1 : ℕ) : ℤ) = ((s : ℤ) - (t : ℤ)) - 1 := by omega
        rw [hexp, zpow_sub_one₀ hα0.ne']
        field_simp [hft, hft1, hα0.ne']
      · have hexp0 : (t : ℤ) - ((t + 1 : ℕ) : ℤ) = -1 := by omega
        rw [hexp0, zpow_neg_one]
    have hDenomStep : bhDenom α fSeq τ (t + 1) a =
        (fSeq (τ + t) / fSeq (τ + ((t + 1 : ℕ) : ℤ)) * α⁻¹) *
          (bhDenom α fSeq τ t a + (α - 1) * a) := by
      rw [bhDenom, bhDenom, hSumStep, pow_succ]
      field_simp [hft, hft1, hα0.ne']
      ring
    rw [show τ + ((t + 1 : ℕ) : ℤ) = (τ + t) + 1 by push_cast; ring,
      genSol_succ_of_le _ (by omega), ih, asyBevertonHoltRhs_apply,
      show τ + (t : ℤ) + 1 = τ + ((t + 1 : ℕ) : ℤ) by push_cast; ring, hDenomStep]
    have hSumPos : bhDenom α fSeq τ t a + (α - 1) * a ≠ 0 := by positivity
    field_simp [hft, hft1, hα0.ne', hDt, hSumPos]

/-- Closed-form iterates of the autonomous Beverton–Holt map `bevertonHoltMap α`
(`α > 1`, `a ≥ 0`). -/
theorem iterate_bevertonHoltMap {α : ℝ} (hα : 1 < α) (t : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (bevertonHoltMap α)^[t] a =
      (α - 1) * a / ((α - 1) / α ^ t + (1 - 1 / α ^ t) * a) := by
  have hEqRhs : asyBevertonHoltRhs α (fun _ ↦ 1) = fun _ ↦ bevertonHoltMap α := by
    ext s v; simp [asyBevertonHoltRhs_apply, bevertonHoltMap_apply]
  have hGen := genSol_asyBevertonHoltRhs hα isDiscreteInterval_univ isUnboundedAbove_univ
    (fSeq := fun _ ↦ 1) (fun _ _ ↦ zero_lt_one) (τ := 0) trivial t ha
  rw [hEqRhs, genSol_autonomous] at hGen
  have hSum1 : (α - 1) * ∑ s ∈ Finset.range t, (1 / 1 : ℝ) * α ^ ((s : ℤ) - (t : ℤ)) =
      1 - 1 / α ^ t := by
    have hα0 : α ≠ 0 := by linarith
    have hα1 : α - 1 ≠ 0 := by linarith
    have hrew : (∑ s ∈ Finset.range t, (1 / 1 : ℝ) * α ^ ((s : ℤ) - (t : ℤ))) =
        (∑ s ∈ Finset.range t, α ^ s) / α ^ t := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [div_self one_ne_zero, one_mul, zpow_sub₀ hα0, zpow_natCast, zpow_natCast]
    rw [hrew, geom_sum_eq hα.ne']
    field_simp [hα0, hα1]
  rw [hGen]
  congr 1
  have h1 : (1 / 1 : ℝ) = 1 := div_one 1
  linear_combination (α - 1) / α ^ t * h1 + a * hSum1

/-- When the weighted ratio sums of `fSeq` converge to `1 / (α - 1)` for every `τ ∈ I` on a
discrete interval `I` unbounded above, `(fSeq τ / fSeq (τ + t)) / α ^ t → 0` as `t → ∞`. -/
theorem tendsto_asyBevertonHolt_head_zero {α : ℝ} {I : Set ℤ}
    (hI : IsDiscreteInterval I) (htop : IsUnboundedAbove I) {fSeq : ℤ → ℝ}
    (hSum : ∀ τ ∈ I, Tendsto (fun t : ℕ ↦ ∑ s ∈ Finset.range t,
      (fSeq (τ + s) / fSeq (τ + t)) * α ^ ((s : ℤ) - (t : ℤ))) atTop (𝓝 (1 / (α - 1))))
    {τ : ℤ} (hτ : τ ∈ I) :
    Tendsto (fun t : ℕ ↦ (fSeq τ / fSeq (τ + t)) / α ^ t) atTop (𝓝 0) := by
  have hτ1 : τ + 1 ∈ I := hI.add_nat_mem htop hτ 1
  have hDiff : ∀ t : ℕ,
      (fSeq τ / fSeq (τ + ((t + 1 : ℕ) : ℤ))) / α ^ (t + 1) =
        bhSum α fSeq τ (t + 1) - bhSum α fSeq (τ + 1) t := fun t ↦ by
    rw [bhSum, Finset.sum_range_succ']
    have h0 : (fSeq (τ + ((0 : ℕ) : ℤ)) / fSeq (τ + ((t + 1 : ℕ) : ℤ))) *
        α ^ (((0 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ)) =
        (fSeq τ / fSeq (τ + ((t + 1 : ℕ) : ℤ))) / α ^ (t + 1) := by
      simp only [Nat.cast_zero, add_zero, zero_sub, zpow_neg, zpow_natCast, div_eq_mul_inv]
    have hshift : (∑ k ∈ Finset.range t,
        (fSeq (τ + ((k + 1 : ℕ) : ℤ)) / fSeq (τ + ((t + 1 : ℕ) : ℤ))) *
          α ^ (((k + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ))) = bhSum α fSeq (τ + 1) t := by
      rw [bhSum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h1 : τ + ((k + 1 : ℕ) : ℤ) = (τ + 1) + (k : ℤ) := by push_cast; ring
      have h2 : τ + ((t + 1 : ℕ) : ℤ) = (τ + 1) + (t : ℤ) := by push_cast; ring
      have h3 : ((k + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) = (k : ℤ) - (t : ℤ) := by omega
      rw [h1, h2, h3]
    linarith
  have hSuccLim : Tendsto (fun t : ℕ ↦
      (fSeq τ / fSeq (τ + ((t + 1 : ℕ) : ℤ))) / α ^ (t + 1)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun t : ℕ ↦ bhSum α fSeq τ (t + 1) - bhSum α fSeq (τ + 1) t)
        atTop (𝓝 (1 / (α - 1) - 1 / (α - 1))) :=
      ((hSum τ hτ).comp (tendsto_add_atTop_nat 1)).sub (hSum (τ + 1) hτ1)
    rw [sub_self] at hsub
    exact hsub.congr fun t ↦ (hDiff t).symm
  exact (tendsto_add_atTop_iff_nat 1).mp hSuccLim

/-- When `α > 1`, `fSeq` is positive on `I`, and its weighted ratio sums converge to
`1 / (α - 1)`, trajectories of `asyBevertonHoltRhs α fSeq` from `τ ∈ I` converge to `α - 1`
uniformly on `[aBar, ∞)` for every `aBar > 0`. -/
theorem tendsto_genSol_asyBevertonHoltRhs_uniform_Ici {α : ℝ} (hα : 1 < α) {I : Set ℤ}
    (hI : IsDiscreteInterval I) (htop : IsUnboundedAbove I) {fSeq : ℤ → ℝ}
    (hf : ∀ s ∈ I, 0 < fSeq s)
    (hSum : ∀ τ ∈ I, Tendsto (fun t : ℕ ↦ ∑ s ∈ Finset.range t,
      (fSeq (τ + s) / fSeq (τ + t)) * α ^ ((s : ℤ) - (t : ℤ))) atTop (𝓝 (1 / (α - 1))))
    {aBar : ℝ} (haBar : 0 < aBar) {τ : ℤ} (hτ : τ ∈ I) :
    Tendsto (fun t : ℕ ↦
      ⨆ a ∈ Set.Ici aBar, edist (genSol (asyBevertonHoltRhs α fSeq) (τ + t) τ a) (α - 1))
      atTop (𝓝 0) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  let p : ℕ → ℝ := fun t ↦ ((α - 1) / α ^ t) * (fSeq τ / fSeq (τ + t))
  let S : ℕ → ℝ := bhSum α fSeq τ
  have hp_lim : Tendsto p atTop (𝓝 0) := by
    have hhead := (tendsto_asyBevertonHolt_head_zero hI htop hSum hτ).const_mul (α - 1)
    rw [mul_zero] at hhead
    exact hhead.congr fun t ↦ by dsimp [p]; ring
  have hS_lim : Tendsto S atTop (𝓝 (1 / (α - 1))) := hSum τ hτ
  have hS_ne : (1 / (α - 1) : ℝ) ≠ 0 := one_div_ne_zero hα1.ne'
  let B : ℕ → ℝ := fun t ↦ |1 - (α - 1) * S t| / S t + p t / (aBar * S t)
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    have hnum1 : Tendsto (fun t ↦ |1 - (α - 1) * S t|) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t ↦ 1 - (α - 1) * S t) atTop (𝓝 (1 - (α - 1) * (1 / (α - 1)))) :=
        tendsto_const_nhds.sub (hS_lim.const_mul (α - 1))
      rw [mul_one_div_cancel hα1.ne', sub_self] at h1
      simpa using h1.abs
    have h1 := hnum1.div hS_lim hS_ne
    have h2 := hp_lim.div (hS_lim.const_mul aBar) (mul_ne_zero haBar.ne' hS_ne)
    simpa [B] using h1.add h2
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hS_lim) (1 / (2 * (α - 1))) (by positivity)
  have hOf : Tendsto (fun t : ℕ ↦ ENNReal.ofReal (B t)) atTop (𝓝 0) :=
    ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp hB_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hOf
    (Filter.Eventually.of_forall fun _ ↦ bot_le) (eventually_atTop.mpr ⟨N, fun t ht ↦ ?_⟩)
  have hSt_pos : 0 < S t := by
    have hd := hN t ht
    rw [Real.dist_eq, abs_lt] at hd
    have hhalf : 1 / (2 * (α - 1)) = (1 / (α - 1)) / 2 := by field_simp [hα1.ne']
    linarith [hd.1, one_div_pos.mpr hα1]
  have hp_pos : 0 < p t := by
    dsimp [p]
    have := hf τ hτ
    have := hf _ (hI.add_nat_mem htop hτ t)
    positivity
  refine iSup₂_le fun a ha ↦ ?_
  rw [mem_Ici] at ha
  have ha0 : 0 < a := lt_of_lt_of_le haBar ha
  rw [edist_dist, Real.dist_eq, genSol_asyBevertonHoltRhs hα hI htop hf hτ t ha0.le]
  refine ENNReal.ofReal_le_ofReal ?_
  change |(α - 1) * a / (p t + (α - 1) * a * S t) - (α - 1)| ≤ B t
  have hDen_pos : 0 < p t + (α - 1) * a * S t := by positivity
  have hId : (α - 1) * a / (p t + (α - 1) * a * S t) - (α - 1) =
      ((α - 1) * a * (1 - (α - 1) * S t)) / (p t + (α - 1) * a * S t) -
        ((α - 1) * p t) / (p t + (α - 1) * a * S t) := by
    field_simp [hDen_pos.ne']
    ring
  rw [hId]
  have hSubAbs :
      |((α - 1) * a * (1 - (α - 1) * S t)) / (p t + (α - 1) * a * S t) -
          ((α - 1) * p t) / (p t + (α - 1) * a * S t)| ≤
        ((α - 1) * a * |1 - (α - 1) * S t|) / (p t + (α - 1) * a * S t) +
          ((α - 1) * p t) / (p t + (α - 1) * a * S t) := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_mul, abs_of_pos (mul_pos hα1 ha0), abs_of_pos hDen_pos]
    · rw [abs_of_pos (by positivity)]
  have hL1 : ((α - 1) * a * |1 - (α - 1) * S t|) / (p t + (α - 1) * a * S t) ≤
      |1 - (α - 1) * S t| / S t := by
    have hle : ((α - 1) * a * |1 - (α - 1) * S t|) / (p t + (α - 1) * a * S t) ≤
        ((α - 1) * a * |1 - (α - 1) * S t|) / ((α - 1) * a * S t) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hne : (α - 1) * a ≠ 0 := (mul_pos hα1 ha0).ne'
    exact hle.trans_eq (mul_div_mul_left _ _ hne)
  have hL2 : ((α - 1) * p t) / (p t + (α - 1) * a * S t) ≤ p t / (aBar * S t) := by
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha hα1.le) hSt_pos.le
    have hle : ((α - 1) * p t) / (p t + (α - 1) * a * S t) ≤
        ((α - 1) * p t) / ((α - 1) * (aBar * S t)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    exact hle.trans_eq (mul_div_mul_left _ _ hα1.ne')
  exact hSubAbs.trans (add_le_add hL1 hL2)

private lemma tendsto_bhSum_const_one {α : ℝ} (hα : 1 < α) :
    Tendsto (fun t : ℕ ↦ ∑ s ∈ Finset.range t, (1 / 1 : ℝ) * α ^ ((s : ℤ) - (t : ℤ)))
      atTop (𝓝 (1 / (α - 1))) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hpow0 : Tendsto (fun t : ℕ ↦ (α⁻¹) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hα)
  have hlim : Tendsto (fun t : ℕ ↦ ((1 : ℝ) - (α⁻¹) ^ t) / (α - 1))
      atTop (𝓝 (((1 : ℝ) - 0) / (α - 1))) :=
    (tendsto_const_nhds.sub hpow0).div_const (α - 1)
  rw [sub_zero] at hlim
  refine hlim.congr fun t ↦ ?_
  have hrew : (∑ s ∈ Finset.range t, (1 / 1 : ℝ) * α ^ ((s : ℤ) - (t : ℤ))) =
      (∑ s ∈ Finset.range t, α ^ s) / α ^ t := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [div_self one_ne_zero, one_mul, zpow_sub₀ hα0.ne', zpow_natCast, zpow_natCast]
  rw [hrew, geom_sum_eq hα.ne', inv_pow]
  field_simp [hα0.ne', hα1.ne']

/-- For `α > 1` and `aBar > 0`, iterates `(bevertonHoltMap α)^[t] a` converge to `α - 1` uniformly
on `[aBar, ∞)`. -/
theorem tendsto_bevertonHoltMap_iterate_uniform {α : ℝ} (hα : 1 < α) {aBar : ℝ}
    (haBar : 0 < aBar) :
    Tendsto (fun t : ℕ ↦ ⨆ a ∈ Set.Ici aBar, edist ((bevertonHoltMap α)^[t] a) (α - 1))
      atTop (𝓝 0) ∧
    Tendsto (fun t : ℕ ↦ sSup ((fun a ↦ |(bevertonHoltMap α)^[t] a - (α - 1)|) '' Set.Ici aBar))
      atTop (𝓝 0) := by
  have hEqRhs : asyBevertonHoltRhs α (fun _ ↦ 1) = fun _ ↦ bevertonHoltMap α := by
    ext s v; simp [asyBevertonHoltRhs_apply, bevertonHoltMap_apply]
  have hEdist := tendsto_genSol_asyBevertonHoltRhs_uniform_Ici hα isDiscreteInterval_univ
    isUnboundedAbove_univ (fSeq := fun _ ↦ 1) (fun _ _ ↦ zero_lt_one)
    (fun _ _ ↦ tendsto_bhSum_const_one hα) haBar (τ := 0) trivial
  rw [hEqRhs] at hEdist
  simp only [genSol_autonomous] at hEdist
  have hSup := tendsto_sSup_dist_of_tendsto_biSup_edist_fn
    (g₁ := fun t a ↦ (bevertonHoltMap α)^[t] a) (g₂ := fun _ _ ↦ α - 1) (A := Set.Ici aBar) hEdist
  exact ⟨hEdist, hSup.congr fun t ↦ by simp only [Real.dist_eq]⟩

/-- When `α > 1`, `fSeq` is positive on `I`, and its weighted ratio sums converge to
`1 / (α - 1)`, trajectories of `asyBevertonHoltRhs α fSeq` from `τ ∈ I` converge uniformly to
iterates of `bevertonHoltMap α` on every subset `A ⊆ [aBar, ∞)` with `aBar > 0`. -/
theorem tendsto_asyBevertonHoltRhs_uniform {α : ℝ} (hα : 1 < α) {I : Set ℤ}
    (hI : IsDiscreteInterval I) (htop : IsUnboundedAbove I) {fSeq : ℤ → ℝ}
    (hf : ∀ s ∈ I, 0 < fSeq s)
    (hSum : ∀ τ ∈ I, Tendsto (fun t : ℕ ↦ ∑ s ∈ Finset.range t,
      (fSeq (τ + s) / fSeq (τ + t)) * α ^ ((s : ℤ) - (t : ℤ))) atTop (𝓝 (1 / (α - 1))))
    {aBar : ℝ} (haBar : 0 < aBar) {A : Set ℝ} (hA : A ⊆ Set.Ici aBar) {τ : ℤ} (hτ : τ ∈ I) :
    Tendsto (fun t : ℕ ↦
      ⨆ a ∈ A, edist (genSol (asyBevertonHoltRhs α fSeq) (τ + t) τ a)
        ((bevertonHoltMap α)^[t] a)) atTop (𝓝 0) ∧
    Tendsto (fun t : ℕ ↦
      sSup ((fun a ↦ |genSol (asyBevertonHoltRhs α fSeq) (τ + t) τ a -
        (bevertonHoltMap α)^[t] a|) '' A)) atTop (𝓝 0) := by
  have h1 := tendsto_genSol_asyBevertonHoltRhs_uniform_Ici hα hI htop hf hSum haBar hτ
  have h2 := (tendsto_bevertonHoltMap_iterate_uniform hα haBar).1
  have hSum0 : Tendsto (fun t : ℕ ↦
      (⨆ a ∈ Set.Ici aBar, edist (genSol (asyBevertonHoltRhs α fSeq) (τ + t) τ a) (α - 1)) +
        ⨆ a ∈ Set.Ici aBar, edist ((bevertonHoltMap α)^[t] a) (α - 1)) atTop (𝓝 0) := by
    simpa using h1.add h2
  have hEdist : Tendsto (fun t : ℕ ↦
      ⨆ a ∈ A, edist (genSol (asyBevertonHoltRhs α fSeq) (τ + t) τ a)
        ((bevertonHoltMap α)^[t] a)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum0 (fun _ ↦ bot_le) fun t ↦
      iSup₂_le fun a ha ↦ (edist_triangle _ (α - 1) _).trans (add_le_add
        (le_biSup (fun b ↦ edist (genSol (asyBevertonHoltRhs α fSeq) (τ + t) τ b) (α - 1))
          (hA ha))
        (edist_comm (α - 1) ((bevertonHoltMap α)^[t] a) ▸
          le_biSup (fun b ↦ edist ((bevertonHoltMap α)^[t] b) (α - 1)) (hA ha)))
  exact ⟨hEdist, (tendsto_sSup_dist_of_tendsto_biSup_edist hEdist).congr fun t ↦ by
    simp only [Real.dist_eq]⟩

private lemma one_sub_pow_le_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    1 - (1 - x) ^ n ≤ (n : ℝ) * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow_le : (1 - x) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hmul : x * (1 - x) ^ n ≤ x := mul_le_of_le_one_right hx0 hpow_le
    rw [pow_succ, Nat.cast_succ]
    nlinarith

private lemma weighted_geom_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℕ) :
    ∑ k ∈ Finset.range t, ((k : ℝ) + 1) * r ^ (k + 1) ≤ r / (1 - r) ^ 2 := by
  have hIdent : (1 - r) ^ 2 * ∑ k ∈ Finset.range t, ((k : ℝ) + 1) * r ^ (k + 1) =
      r - r ^ (t + 1) * (1 + (t : ℝ) * (1 - r)) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast; ring
  have h1r : 0 < (1 - r) ^ 2 := sq_pos_of_pos (by linarith)
  rw [le_div_iff₀ h1r, mul_comm, hIdent]
  have hnonneg : 0 ≤ r ^ (t + 1) * (1 + (t : ℝ) * (1 - r)) :=
    mul_nonneg (pow_nonneg hr0 _) (by positivity)
  linarith

/-- For `α > 1`, `n : ℕ`, and `c : ℝ` with `(t : ℝ) + c > 0` on `I`, the polynomial sequence
`t ↦ ((t : ℝ) + c) ^ n` has weighted ratio sums converging to `1 / (α - 1)` at every `τ ∈ I`. -/
theorem tendsto_asyBevertonHoltSum_poly {α : ℝ} (hα : 1 < α) {I : Set ℤ} (n : ℕ) {c : ℝ}
    (hc : ∀ t ∈ I, 0 < (t : ℝ) + c) {τ : ℤ} (hτ : τ ∈ I) :
    Tendsto (fun t : ℕ ↦ ∑ s ∈ Finset.range t,
      ((((τ + s : ℤ) : ℝ) + c) ^ n / (((τ + t : ℤ) : ℝ) + c) ^ n) *
        α ^ ((s : ℤ) - (t : ℤ))) atTop (𝓝 (1 / (α - 1))) := by
  let C : ℝ := (τ : ℝ) + c
  have hC : 0 < C := hc τ hτ
  let r : ℝ := α⁻¹
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hr0 : 0 < r := inv_pos.mpr hα0
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hα
  have hGeomLim : Tendsto (fun t : ℕ ↦ ∑ k ∈ Finset.range t, r ^ (k + 1))
      atTop (𝓝 (1 / (α - 1))) := by
    have hpow0 : Tendsto (fun t : ℕ ↦ r ^ t) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
    have hlim : Tendsto (fun t : ℕ ↦ r * ((1 : ℝ) - r ^ t) / (1 - r))
        atTop (𝓝 (r * ((1 : ℝ) - 0) / (1 - r))) :=
      ((tendsto_const_nhds.sub hpow0).const_mul r).div_const (1 - r)
    have hval : r * ((1 : ℝ) - 0) / (1 - r) = 1 / (α - 1) := by
      dsimp [r]
      field_simp [hα0.ne', hα1.ne', (by linarith : (1 : ℝ) - α⁻¹ ≠ 0)]
      ring
    rw [hval] at hlim
    refine hlim.congr fun t ↦ ?_
    have hsum : (∑ k ∈ Finset.range t, r ^ (k + 1)) = r * ∑ k ∈ Finset.range t, r ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
    rw [hsum, geom_sum_eq hr1.ne]
    field_simp [(by linarith : (1 : ℝ) - r ≠ 0), (by linarith : r - 1 ≠ 0)]
    ring
  have hInvLim : Tendsto (fun t : ℕ ↦ ((n : ℝ) * (r / (1 - r) ^ 2)) / (C + (t : ℝ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℕ ↦ (C + (t : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_left atTop C tendsto_natCast_atTop_atTop)
    have h2 := h1.const_mul ((n : ℝ) * (r / (1 - r) ^ 2))
    rw [mul_zero] at h2
    exact h2.congr fun t ↦ by ring
  have hDiff0 : Tendsto (fun t : ℕ ↦
      (∑ k ∈ Finset.range t, r ^ (k + 1)) -
        ∑ s ∈ Finset.range t,
          ((((τ + s : ℤ) : ℝ) + c) ^ n / (((τ + t : ℤ) : ℝ) + c) ^ n) *
            α ^ ((s : ℤ) - (t : ℤ))) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hInvLim
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
    simp only [sub_zero, Real.norm_eq_abs]
    have hRefl : (∑ s ∈ Finset.range t,
          ((((τ + s : ℤ) : ℝ) + c) ^ n / (((τ + t : ℤ) : ℝ) + c) ^ n) *
            α ^ ((s : ℤ) - (t : ℤ))) =
        ∑ k ∈ Finset.range t, (1 - ((k : ℝ) + 1) / (C + (t : ℝ))) ^ n * r ^ (k + 1) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hs_int : ((t - 1 - k : ℕ) : ℤ) - (t : ℤ) = -((k + 1 : ℕ) : ℤ) := by omega
      have hpow_eq : α ^ (((t - 1 - k : ℕ) : ℤ) - (t : ℤ)) = r ^ (k + 1) := by
        rw [hs_int, zpow_neg, zpow_natCast, ← inv_pow]
      rw [← div_pow, hpow_eq]
      congr 2
      have hcast : ((t - 1 - k : ℕ) : ℝ) = (t : ℝ) - ((k : ℝ) + 1) := by
        have h1 : (t - 1 - k) + (k + 1) = t := by omega
        have h2 : ((t - 1 - k : ℕ) : ℝ) + ((k : ℝ) + 1) = (t : ℝ) := by exact_mod_cast h1
        linarith
      push_cast; rw [hcast]; dsimp [C]
      field_simp [(by linarith [hC] : (τ : ℝ) + (t : ℝ) + c ≠ 0),
        (by linarith [hC] : (τ : ℝ) + c + (t : ℝ) ≠ 0)]
      ring
    rw [hRefl, ← Finset.sum_sub_distrib]
    have hNonneg : ∀ k ∈ Finset.range t,
        0 ≤ r ^ (k + 1) - (1 - ((k : ℝ) + 1) / (C + (t : ℝ))) ^ n * r ^ (k + 1) := fun k hk ↦ by
      rw [Finset.mem_range] at hk
      have hx0 : 0 ≤ ((k : ℝ) + 1) / (C + (t : ℝ)) := by positivity
      have hx1 : ((k : ℝ) + 1) / (C + (t : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hk' : (k : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast hk
        linarith
      have hp : (1 - ((k : ℝ) + 1) / (C + (t : ℝ))) ^ n ≤ 1 :=
        pow_le_one₀ (by linarith) (by linarith)
      nlinarith [pow_pos hr0 (k + 1)]
    rw [abs_of_nonneg (Finset.sum_nonneg hNonneg)]
    have hTermLe : ∀ k ∈ Finset.range t,
        r ^ (k + 1) - (1 - ((k : ℝ) + 1) / (C + (t : ℝ))) ^ n * r ^ (k + 1) ≤
          ((n : ℝ) / (C + (t : ℝ))) * (((k : ℝ) + 1) * r ^ (k + 1)) := fun k hk ↦ by
      rw [Finset.mem_range] at hk
      have hx0 : 0 ≤ ((k : ℝ) + 1) / (C + (t : ℝ)) := by positivity
      have hx1 : ((k : ℝ) + 1) / (C + (t : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hk' : (k : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast hk
        linarith
      have hbern := one_sub_pow_le_mul hx0 hx1 n
      have hmul := mul_le_mul_of_nonneg_right hbern (pow_nonneg hr0.le (k + 1))
      calc r ^ (k + 1) - (1 - ((k : ℝ) + 1) / (C + (t : ℝ))) ^ n * r ^ (k + 1)
          = (1 - (1 - ((k : ℝ) + 1) / (C + (t : ℝ))) ^ n) * r ^ (k + 1) := by ring
        _ ≤ ((n : ℝ) * (((k : ℝ) + 1) / (C + (t : ℝ)))) * r ^ (k + 1) := hmul
        _ = ((n : ℝ) / (C + (t : ℝ))) * (((k : ℝ) + 1) * r ^ (k + 1)) := by ring
    refine (Finset.sum_le_sum hTermLe).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (weighted_geom_sum_le hr0.le hr1 t)
      (by positivity)).trans_eq (by ring)
  simpa using hGeomLim.sub hDiff0

/-- On `natZeroInterval`, for `α > 1`, `n : ℕ`, and `c > 0`, trajectories of
`asyBevertonHoltRhs α (fun s ↦ ((s : ℝ) + c) ^ n)` converge uniformly to iterates of
`bevertonHoltMap α` on every `A ⊆ [aBar, ∞)` with `aBar > 0`. -/
theorem tendsto_asyBevertonHoltRhs_poly_natZeroInterval {α : ℝ} (hα : 1 < α) (n : ℕ)
    {c : ℝ} (hc : 0 < c) {aBar : ℝ} (haBar : 0 < aBar) {A : Set ℝ} (hA : A ⊆ Set.Ici aBar)
    {τ : ℤ} (hτ : τ ∈ natZeroInterval) :
    Tendsto (fun t : ℕ ↦
      ⨆ a ∈ A, edist
        (genSol (asyBevertonHoltRhs α (fun s ↦ ((s : ℝ) + c) ^ n)) (τ + t) τ a)
        ((bevertonHoltMap α)^[t] a)) atTop (𝓝 0) ∧
    Tendsto (fun t : ℕ ↦
      sSup ((fun a ↦ |genSol (asyBevertonHoltRhs α (fun s ↦ ((s : ℝ) + c) ^ n)) (τ + t) τ a -
        (bevertonHoltMap α)^[t] a|) '' A)) atTop (𝓝 0) := by
  have hc_pos : ∀ s ∈ natZeroInterval, 0 < (s : ℝ) + c := fun s hs ↦ by
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast mem_natZeroInterval_iff.mp hs
    linarith
  exact tendsto_asyBevertonHoltRhs_uniform hα isDiscreteInterval_natZeroInterval
    isUnboundedAbove_natZeroInterval (fun s hs ↦ pow_pos (hc_pos s hs) n)
    (fun σ hσ ↦ tendsto_asyBevertonHoltSum_poly hα n hc_pos hσ) haBar hA hτ

end Example412

end Papers.arxiv_2205_05556

end
