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

public import Papers.arxiv_2205_05556.IntegrodifferenceOperators
public import Papers.arxiv_2205_05556.PullbackConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Pullback Dynamics and Spatial Beverton–Holt Integrodifference Equations

Pullback attractors for additive integrodifference equations, a sharpness counterexample to
single-time product decay, and the spatial Beverton–Holt integrodifference equation from Section 5
of `arXiv:2205.05556v1` under standard Lean axioms.

## Main declarations

* `ideAbsorbingSet`, `forall_tendsto_prod_of_exists_pos`, `thm52_ide_pullbackAttractor`,
  `thm52_ide_pullbackAttractor_of_pos`: absorbing set and pullback attractor theorems.
* `not_isCompact_ideStateSet_Icc`, `thm52_exists_T_ide_counterexample`: non-compactness of bounded
  continuous-function cones and counterexample to single-time Lipschitz product decay.
* `spatialBevertonHoltMaxRate`, `spatialBevertonHoltG`, `spatialBevertonHoltK`,
  `spatialBevertonHoltKappa`, `spatialBevertonHoltRhs`, `spatialBevertonHolt_pullbackAttractor`,
  `spatialBevertonHolt_pullbackAttractor_of_lt_one`, `spatialBevertonHolt_example_instantiation`:
  spatial Beverton–Holt operators, pullback attractors, and $[-\pi, \pi]$ Laplace instantiation.

## Source correspondence

* `ForwardPullbackDynamics.tex`, Section 5:
  * Theorem 5.2 (, L1281--1287): `ideAbsorbingSet`,
    `forall_tendsto_prod_of_exists_pos`, `thm52_ide_pullbackAttractor`,
    `thm52_ide_pullbackAttractor_of_pos`.
  * Example 5.3 (, L1295--1323): `spatialBevertonHoltMaxRate` through
    `spatialBevertonHolt_example_instantiation`.

## Formalization Notes

* Theorem 5.2 (, L1281--1283) states $\prod_{s=-\infty}^{T-1} \ell_s = 0$ at a
  single time $T \in \mathbb{I}$, which fails when $\ell_{T-1} = 0$ and $\ell_s = 1$ for $s < T-1$
  (`thm52_exists_T_ide_counterexample`); `thm52_ide_pullbackAttractor` requires all $T \in
  \mathbb{I}$, and `thm52_ide_pullbackAttractor_of_pos` recovers single-$T$ sufficiency when
  $\ell_s > 0$ (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2205_05556

open Set Filter Topology Bornology MeasureTheory
open scoped NNReal ENNReal

/-! ### Pullback attractors for additive integrodifference equations -/

/-- Nonautonomous absorbing set
$\mathcal{A} := \{(t, u) \in \mathcal{U} : \|u\| \le \gamma_{t^\ast} + \rho_{t^\ast}\}$ for
additive integrodifference equations. -/
noncomputable def ideAbsorbingSet {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] {d : ℕ} (I : Set ℤ) (μ : Measure Ω) (Z : Set (EucSpace d))
    (γ : ℤ → ℝ) (κ : ℤ → Ω → Ω → ℝ) : Set (ℤ × C(Ω, EucSpace d)) :=
  {p ∈ extDomain I (fun _ ↦ ideStateSet Ω Z) |
    ‖p.2‖ ≤ γ (ideStepIndex I p.1) + urysohnBound μ (κ (ideStepIndex I p.1))}
lemma ideAbsorbingSet_def {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    {d : ℕ} (I : Set ℤ) (μ : Measure Ω) (Z : Set (EucSpace d)) (γ : ℤ → ℝ)
    (κ : ℤ → Ω → Ω → ℝ) : ideAbsorbingSet I μ Z γ κ = {p ∈ extDomain I (fun _ ↦ ideStateSet Ω Z) |
      ‖p.2‖ ≤ γ (ideStepIndex I p.1) + urysohnBound μ (κ (ideStepIndex I p.1))} := by rfl
@[simp] lemma mem_ideAbsorbingSet_iff {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] {d : ℕ} {I : Set ℤ} {μ : Measure Ω} {Z : Set (EucSpace d)}
    {γ : ℤ → ℝ} {κ : ℤ → Ω → Ω → ℝ} {t : ℤ} {u : C(Ω, EucSpace d)} :
    (t, u) ∈ ideAbsorbingSet I μ Z γ κ ↔ t ∈ I ∧ u ∈ ideStateSet Ω Z ∧
      ‖u‖ ≤ γ (ideStepIndex I t) + urysohnBound μ (κ (ideStepIndex I t)) := by
  simp [ideAbsorbingSet_def, mem_extDomain_iff, and_assoc]

private lemma prod_Ico_split {ℓ : ℤ → ℝ} {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∏ s ∈ Finset.Ico a c, ℓ s = (∏ s ∈ Finset.Ico a b, ℓ s) * ∏ s ∈ Finset.Ico b c, ℓ s := by
  have hdisj : Disjoint (Finset.Ico a b) (Finset.Ico b c) :=
    Finset.disjoint_left.mpr fun s h1 h2 ↦ by rw [Finset.mem_Ico] at h1 h2; omega
  have hunion : Finset.Ico a c = Finset.Ico a b ∪ Finset.Ico b c := by
    ext s; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  rw [hunion, Finset.prod_union hdisj]

/-- Propagation of $\lim_{n \to \infty} \prod_{s=T-n}^{T-1} \ell_s = 0$ from a single $T_0 \in
\mathbb{I}$ to all $T \in \mathbb{I}$ when $\ell_s > 0$ for all $s \in \mathbb{I}'$. -/
theorem forall_tendsto_prod_of_exists_pos {I : Set ℤ} (hI : IsDiscreteInterval I) {ℓ : ℤ → ℝ}
    (hpos : ∀ s ∈ stepSet I, 0 < ℓ s) {T₀ : ℤ} (hT₀ : T₀ ∈ I)
    (hlim : Tendsto (fun n : ℕ ↦ ∏ s ∈ Finset.Ico (T₀ - (n : ℤ)) T₀, ℓ s) atTop (𝓝 0)) :
    ∀ T ∈ I, Tendsto (fun n : ℕ ↦ ∏ s ∈ Finset.Ico (T - (n : ℤ)) T, ℓ s) atTop (𝓝 0) := by
  intro T hT; rcases le_or_gt T T₀ with hTT₀ | hT₀T
  · let m : ℕ := (T₀ - T).toNat; let c : ℝ := ∏ s ∈ Finset.Ico T T₀, ℓ s
    have hc_pos : 0 < c := Finset.prod_pos fun s hs ↦ by
      rw [Finset.mem_Ico] at hs; exact hpos s (hI.mem_stepSet_of_lt hT hT₀ hs.1 hs.2)
    have hlim' := (hlim.comp (tendsto_add_atTop_nat m)).div_const c; simp only [zero_div] at hlim'
    refine hlim'.congr fun n ↦ ?_; dsimp only [Function.comp_apply]
    rw [show T₀ - ((n + m : ℕ) : ℤ) = T - (n : ℤ) by dsimp [m]; omega,
      prod_Ico_split (b := T) (by omega) hTT₀, mul_div_cancel_right₀ _ hc_pos.ne']
  · let m : ℕ := (T - T₀).toNat; let c : ℝ := ∏ s ∈ Finset.Ico T₀ T, ℓ s
    have hlim' : Tendsto (fun n : ℕ ↦
        (∏ s ∈ Finset.Ico (T₀ - ((n - m : ℕ) : ℤ)) T₀, ℓ s) * c) atTop (𝓝 0) := by
      simpa [zero_mul] using (hlim.comp (tendsto_sub_atTop_nat m)).mul_const c
    refine hlim'.congr' (eventually_atTop.mpr ⟨m, fun n hn ↦ ?_⟩)
    rw [show T₀ - ((n - m : ℕ) : ℤ) = T - (n : ℤ) by dsimp [m]; omega,
      ← prod_Ico_split (b := T₀) (by dsimp [m] at hn; omega) hT₀T.le]

section IdePullbackAttractor
variable {Ω : Type*} [PseudoMetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] {d : ℕ} {μ : Measure Ω} {I : Set ℤ} {Z : Set (EucSpace d)}
  {g : ℤ → Ω → EucSpace d → EucSpace d} {k : ℤ → Ω → Ω → EucSpace d → EucSpace d}
  {κ : ℤ → Ω → Ω → ℝ} {γ ℓ : ℤ → ℝ}

omit [MeasurableSpace Ω] [OpensMeasurableSpace Ω] in
private lemma tendsto_prod_darboConst_nemytskiiOp_of_tendsto_lip (hI : IsDiscreteInterval I)
    (hbot : IsUnboundedBelow I) (hg : ∀ t ∈ stepSet I, HypH1 (g t) Z (γ t) (ℓ t)) {T : ℤ}
    (hT : T ∈ I)
    (hProd : Tendsto (fun n : ℕ ↦ ∏ s ∈ Finset.Ico (T - (n : ℤ)) T, ℓ s) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∏ s ∈ Finset.Ico (T - (n : ℤ)) T,
      darboConst (nemytskiiOp (g s) Z) (ideStateSet Ω Z)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hProd
    (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ darboConst_nonneg _ _) fun n ↦ ?_
  gcongr with s hs
  · intro i _; exact darboConst_nonneg (nemytskiiOp (g i) Z) (ideStateSet Ω Z)
  · rw [Finset.mem_Ico] at hs
    exact darboConst_nemytskiiOp_le
      (hg s (hI.mem_stepSet_of_lt (hI.sub_nat_mem hbot hT n) hT hs.1 hs.2))

/-- Under uniform bounds on $\gamma_t$ and $\rho_t$ and backward product decay
$\lim_{n \to \infty} \prod_{s=T-n}^{T-1} \ell_s = 0$ for all $T \in \mathbb{I}$, an additive
integrodifference equation admits a unique bounded pullback attractor $\mathcal{A}^\star \subseteq
\mathcal{A}$. -/
theorem thm52_ide_pullbackAttractor (hI : IsDiscreteInterval I) (hbot : IsUnboundedBelow I)
    (hZ_ne : Z.Nonempty) (hZ : IsClosed Z) (hg : ∀ t ∈ stepSet I, HypH1 (g t) Z (γ t) (ℓ t))
    (hk2 : ∀ t ∈ stepSet I, HypH2 μ (k t) Z) (hk3 : ∀ t ∈ stepSet I, HypH3 μ (k t) Z (κ t))
    (hbdd_γ : BddAbove ((fun t ↦ γ t) '' stepSet I))
    (hbdd_ρ : BddAbove ((fun t ↦ urysohnBound μ (κ t)) '' stepSet I))
    (hMaps : ∀ t ∈ stepSet I, MapsTo (ideRhs μ g k Z t) (ideStateSet Ω Z) (ideStateSet Ω Z))
    (hProd : ∀ T ∈ I, Tendsto (fun n : ℕ ↦ ∏ s ∈ Finset.Ico (T - (n : ℤ)) T, ℓ s) atTop (𝓝 0)) :
    let U := ideStateSet Ω Z; let F := ideRhs μ g k Z; let 𝒜 := ideAbsorbingSet I μ Z γ κ
    ∃ 𝒜star : Set (ℤ × C(Ω, EucSpace d)), IsPullbackAttractor I (fun _ ↦ U) F 𝒜star ∧
      IsBoundedNonaut I 𝒜star ∧ 𝒜star ⊆ 𝒜 ∧ ∀ ℬ : Set (ℤ × C(Ω, EucSpace d)),
        IsPullbackAttractor I (fun _ ↦ U) F ℬ → IsBoundedNonaut I ℬ → ℬ = 𝒜star := by
  intro U F 𝒜
  have hdiss := prop_ide_dissipativity hI hZ hg hk2 hk3 hbdd_γ hbdd_ρ hMaps
  rcases ideStateSet_nonempty (Ω := Ω) hZ_ne with ⟨u₀, hu₀⟩
  have hNe : ∃ ℬ ⊆ extDomain I (fun _ ↦ U), IsBoundedNonaut I ℬ ∧ IsFibreNonempty I ℬ :=
    ⟨I ×ˢ ({u₀} : Set C(Ω, EucSpace d)),
      fun ⟨t, u⟩ ⟨ht, hu⟩ ↦ mem_extDomain_iff.mpr ⟨ht, by dsimp only at hu; rwa [hu]⟩,
      isBoundedNonaut_iff.mpr ⟨1, u₀, zero_lt_one, fun _ _ _ hu ↦ by
        rcases mem_nonautFibre_iff.mp hu with ⟨_, rfl⟩; simp⟩,
      isFibreNonempty_iff.mpr fun t ht ↦ ⟨u₀, mem_nonautFibre_iff.mpr ⟨ht, rfl⟩⟩⟩
  rcases existsUnique_isPullbackAttractor_of_additive hI hbot
      (fun _ _ ↦ isClosed_ideStateSet hZ) hMaps (fun t _ u _ ↦ ideRhs_def μ g k Z t u)
      (fun t ht ↦ (lipschitzOnWith_nemytskiiOp (hg t ht)).continuousOn)
      (fun t ht ↦ hasDarboCondition_iff.mpr ⟨ℓ t, hasDarboWith_nemytskiiOp (hg t ht)⟩)
      (fun t ht ↦ isCompletelyContinuousOn_urysohnOp (hk2 t ht) (hk3 t ht))
      (isUniformlyPullbackDissipative_iff.mpr ⟨_, (hdiss.2.2.2.2 hbot).2.1⟩) hNe
      (fun T hT ↦ tendsto_prod_darboConst_nemytskiiOp_of_tendsto_lip hI hbot hg hT (hProd T hT))
    with ⟨𝒜star, ⟨hAtt, hBdd⟩, hUniq⟩
  refine ⟨𝒜star, hAtt, hBdd, fun ⟨τ, u⟩ hu ↦ ?_, fun ℬ hℬ hℬ_bdd ↦ hUniq ℬ ⟨hℬ, hℬ_bdd⟩⟩
  have hAtt' := isPullbackAttractor_iff.mp hAtt
  have hτ : τ ∈ I := (mem_extDomain_iff.mp (hAtt'.1 hu)).1
  have hinv := hAtt'.2.2.2.1.image_genSol_eq hI (hI.sub_nat_mem hbot hτ 1) hτ (by omega)
  exact mem_nonautFibre_iff.mp ((hdiss.2.2.2.2 hbot).1 τ hτ 𝒜star hAtt'.1 hBdd 1 le_rfl
    (by rw [hinv]; exact mem_nonautFibre_iff.mpr hu))

/-- When $\ell_s > 0$ on the step set of $\mathbb{I}$, backward product convergence at a single
time $T \in \mathbb{I}$ yields the unique bounded pullback attractor
$\mathcal{A}^\star \subseteq \mathcal{A}$. -/
theorem thm52_ide_pullbackAttractor_of_pos (hI : IsDiscreteInterval I) (hbot : IsUnboundedBelow I)
    (hZ_ne : Z.Nonempty) (hZ : IsClosed Z) (hg : ∀ t ∈ stepSet I, HypH1 (g t) Z (γ t) (ℓ t))
    (hℓ_pos : ∀ s ∈ stepSet I, 0 < ℓ s)
    (hk2 : ∀ t ∈ stepSet I, HypH2 μ (k t) Z) (hk3 : ∀ t ∈ stepSet I, HypH3 μ (k t) Z (κ t))
    (hbdd_γ : BddAbove ((fun t ↦ γ t) '' stepSet I))
    (hbdd_ρ : BddAbove ((fun t ↦ urysohnBound μ (κ t)) '' stepSet I))
    (hMaps : ∀ t ∈ stepSet I, MapsTo (ideRhs μ g k Z t) (ideStateSet Ω Z) (ideStateSet Ω Z))
    (hProd : ∃ T ∈ I, Tendsto (fun n : ℕ ↦ ∏ s ∈ Finset.Ico (T - (n : ℤ)) T, ℓ s) atTop (𝓝 0)) :
    let U := ideStateSet Ω Z; let F := ideRhs μ g k Z; let 𝒜 := ideAbsorbingSet I μ Z γ κ
    ∃ 𝒜star : Set (ℤ × C(Ω, EucSpace d)), IsPullbackAttractor I (fun _ ↦ U) F 𝒜star ∧
      IsBoundedNonaut I 𝒜star ∧ 𝒜star ⊆ 𝒜 ∧ ∀ ℬ : Set (ℤ × C(Ω, EucSpace d)),
        IsPullbackAttractor I (fun _ ↦ U) F ℬ → IsBoundedNonaut I ℬ → ℬ = 𝒜star := by
  rcases hProd with ⟨T₀, hT₀, hlim⟩
  exact thm52_ide_pullbackAttractor hI hbot hZ_ne hZ hg hk2 hk3 hbdd_γ hbdd_ρ hMaps
    (forall_tendsto_prod_of_exists_pos hI hℓ_pos hT₀ hlim)

end IdePullbackAttractor

/-! ### Genuine-carrier IDE counterexample to single-time product decay -/

section SharedScalarHelpers

private noncomputable def euc1CLM : ℝ →L[ℝ] EucSpace 1 :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
private lemma euc1CLM_eq_single (c : ℝ) : euc1CLM c = EuclideanSpace.single (0 : Fin 1) c := by
  ext i; rw [Fin.eq_zero i]; simp [euc1CLM]
private lemma euc1CLM_apply_zero (c : ℝ) : euc1CLM c 0 = c := by simp [euc1CLM_eq_single]
private lemma norm_euc1CLM (c : ℝ) : ‖euc1CLM c‖ = |c| := by
  simp [euc1CLM, norm_smul, PiLp.norm_single]
private lemma norm_euc1_eq_abs (z : EucSpace 1) : ‖z‖ = |z 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma comap_volume_Icc_univ (a b : ℝ) :
    (Measure.comap Subtype.val (volume : Measure ℝ) : Measure (Set.Icc a b)) Set.univ =
      ENNReal.ofReal (b - a) := by
  rw [Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ hs ↦ measurableSet_Icc.subtype_image hs) volume MeasurableSet.univ,
    Subtype.coe_image_univ, Real.volume_Icc]

private lemma isFiniteMeasure_comap_volume_Icc (a b : ℝ) :
    IsFiniteMeasure (Measure.comap Subtype.val (volume : Measure ℝ) : Measure (Set.Icc a b)) :=
  ⟨by rw [comap_volume_Icc_univ a b]; exact ENNReal.ofReal_lt_top⟩

end SharedScalarHelpers

section IdeSingleTimeCounterexample

/-- The bounded closed state set $U = \{u \in C([0, 1], \mathbb{R}^1) : u(x)_0 \in [-1, 1]\}$ is
not compact in the supremum norm, witnessed by $u_n(x) = x^n$. -/
theorem not_isCompact_ideStateSet_Icc :
    ¬ IsCompact (ideStateSet (Set.Icc (0 : ℝ) 1)
      {z : EucSpace 1 | z 0 ∈ Set.Icc (-1 : ℝ) 1}) := by
  intro hcomp; let Ω := Set.Icc (0 : ℝ) 1
  let u : ℕ → C(Ω, EucSpace 1) := fun n ↦
    ⟨fun x ↦ euc1CLM ((x : ℝ) ^ n), euc1CLM.continuous.comp (continuous_subtype_val.pow n)⟩
  have hu_mem : ∀ n : ℕ, u n ∈ ideStateSet Ω {z : EucSpace 1 | z 0 ∈ Set.Icc (-1 : ℝ) 1} :=
    fun n ↦ mem_ideStateSet_iff.mpr fun x ↦ by
      change (u n x) 0 ∈ Set.Icc (-1 : ℝ) 1
      simp only [u, ContinuousMap.coe_mk, euc1CLM_apply_zero, Set.mem_Icc]
      exact ⟨le_trans (by norm_num) (pow_nonneg x.2.1 n), pow_le_one₀ x.2.1 x.2.2⟩
  rcases isCompact_iff_isSeqCompact.mp hcomp hu_mem with ⟨w, _, φ, hφ_mono, hlim⟩
  have hpt : ∀ x : Ω, Tendsto (fun j ↦ (x : ℝ) ^ φ j) atTop (𝓝 (w x 0)) := fun x ↦
    ((((EuclideanSpace.proj (0 : Fin 1)).continuous.comp
      (continuous_eval_const x)).tendsto w).comp hlim).congr
      fun _ ↦ by simp [u, euc1CLM_apply_zero]
  let x₁ : Ω := ⟨1, zero_le_one, le_rfl⟩
  have hw1 : w x₁ 0 = 1 := tendsto_nhds_unique (hpt x₁)
    (by simp only [x₁, one_pow]; exact tendsto_const_nhds)
  have hw0 : ∀ x : Ω, (x : ℝ) < 1 → w x 0 = 0 := fun x hx_lt ↦ tendsto_nhds_unique (hpt x)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one x.2.1 hx_lt).comp hφ_mono.tendsto_atTop)
  have hw_cont : Continuous (fun x : Ω ↦ w x 0) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.comp w.continuous
  rcases Metric.continuous_iff.mp hw_cont x₁ (1 / 2) (by norm_num) with ⟨δ, hδ, hclose⟩
  have hc_lt1 : max (0 : ℝ) (1 - δ / 2) < 1 := max_lt zero_lt_one (by linarith)
  let x₀ : Ω := ⟨max 0 (1 - δ / 2), le_max_left _ _, hc_lt1.le⟩
  have hlt := hclose x₀ (by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hc_lt1)]
    linarith [le_max_right (0 : ℝ) (1 - δ / 2)])
  dsimp only at hlt; rw [hw0 x₀ hc_lt1, hw1, Real.dist_eq] at hlt; norm_num at hlt

/-- Counterexample on $\Omega = [0, 1]$ with Lebesgue measure $\mu$, $d = 1$, $Z = [-1, 1]$, and
$\mathbb{I} = \mathbb{Z}$ showing that single-time product convergence
$\lim_{n \to \infty} \prod_{s=T-n}^{T-1} \ell_s = 0$ without positivity of $\ell_s$ does not imply
existence of a pullback attractor. -/
theorem thm52_exists_T_ide_counterexample :
    let Ω := Set.Icc (0 : ℝ) 1; let μ : Measure Ω := Measure.comap (↑) (volume : Measure ℝ)
    let Z : Set (EucSpace 1) := {z : EucSpace 1 | z 0 ∈ Set.Icc (-1 : ℝ) 1}
    let g : ℤ → Ω → EucSpace 1 → EucSpace 1 := fun t _ z ↦ if t < 0 then z else 0
    let γ : ℤ → ℝ := fun t ↦ if t < 0 then 1 else 0; let ℓ : ℤ → ℝ := γ
    let k : ℤ → Ω → Ω → EucSpace 1 → EucSpace 1 := fun _ _ _ _ ↦ 0
    let κ : ℤ → Ω → Ω → ℝ := fun _ _ _ ↦ 0; let U := ideStateSet Ω Z; let F := ideRhs μ g k Z
    IsFiniteMeasure μ ∧ Z.Nonempty ∧ IsClosed Z ∧
      (∀ t ∈ stepSet (Set.univ : Set ℤ),
        HypH1 (g t) Z (γ t) (ℓ t) ∧ HypH2 μ (k t) Z ∧ HypH3 μ (k t) Z (κ t) ∧ MapsTo (F t) U U) ∧
      BddAbove ((fun t ↦ γ t) '' stepSet (Set.univ : Set ℤ)) ∧
      BddAbove ((fun t ↦ urysohnBound μ (κ t)) '' stepSet (Set.univ : Set ℤ)) ∧
      (∃ T ∈ (Set.univ : Set ℤ),
        Tendsto (fun n : ℕ ↦ ∏ s ∈ Finset.Ico (T - (n : ℤ)) T, ℓ s) atTop (𝓝 0)) ∧
      ¬ IsCompact U ∧ ¬ ∃ 𝒜star : Set (ℤ × C(Ω, EucSpace 1)),
        IsPullbackAttractor Set.univ (fun _ ↦ U) F 𝒜star := by
  intro Ω μ Z g γ ℓ k κ U F
  have hZ_cl : IsClosed Z := isClosed_Icc.preimage (EuclideanSpace.proj 0).continuous
  have hH1 : ∀ t : ℤ, HypH1 (g t) Z (γ t) (ℓ t) := fun t ↦ by
    rw [hypH1_iff]; by_cases ht : t < 0
    · simp only [g, γ, ℓ, ht, ite_true]; exact ⟨fun _ _ ↦ continuous_const, zero_le_one,
        zero_le_one, fun _ z hz ↦ by rw [norm_euc1_eq_abs]; exact abs_le.mpr hz, by simp⟩
    · simp [g, γ, ℓ, ht, continuous_const]
  have hH2 : ∀ t : ℤ, HypH2 μ (k t) Z := fun _ ↦ hypH2_iff.mpr
    ⟨fun _ _ _ ↦ measurable_const, Filter.Eventually.of_forall fun _ _ ↦ continuousOn_const,
      fun r _ ε hε ↦ ⟨1, zero_lt_one, fun _ _ _ ↦ by
        rcases (Z ∩ Metric.closedBall 0 r).eq_empty_or_nonempty with h | h
        · simpa [k, h] using hε
        · simpa [k, h.image_const] using hε⟩⟩
  have hH3 : ∀ t : ℤ, HypH3 μ (k t) Z (κ t) := fun _ ↦ hypH3_iff.mpr
    ⟨fun _ _ ↦ le_rfl, fun _ ↦ integrable_zero _ _ _, ⟨0, by rintro _ ⟨_, rfl⟩; simp [κ]⟩,
      Filter.Eventually.of_forall fun _ _ _ _ ↦ by simp [k, κ]⟩
  have hF_eval : ∀ t : ℤ, ∀ u ∈ U, F t u = if t < 0 then u else 0 := fun t u hu ↦ by
    ext x i; rw [ideRhs_apply, nemytskiiOp_apply_of_mem (hH1 t) hu x,
      urysohnOp_apply_of_mem (hH2 t) (hH3 t) hu x]
    by_cases ht : t < 0 <;> simp [g, k, ht]
  have hMaps : ∀ t : ℤ, MapsTo (F t) U U := fun t u hu ↦ by
    rw [hF_eval t u hu]; split_ifs
    · exact hu
    · exact mem_ideStateSet_iff.mpr fun _ ↦ by simp [Z]
  refine ⟨isFiniteMeasure_comap_volume_Icc 0 1, ⟨0, by simp [Z]⟩, hZ_cl,
    fun t _ ↦ ⟨hH1 t, hH2 t, hH3 t, hMaps t⟩,
    ⟨1, by rintro _ ⟨t, _, rfl⟩; dsimp [γ]; split_ifs <;> norm_num⟩,
    ⟨0, by rintro _ ⟨t, _, rfl⟩; simp [urysohnBound_def, κ]⟩,
    ⟨1, trivial, tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦
      Finset.prod_eq_zero (i := (0 : ℤ)) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        (by simp [ℓ, γ])⟩,
    not_isCompact_ideStateSet_Icc, ?_⟩
  rintro ⟨𝒜star, h𝒜⟩; have h𝒜' := isPullbackAttractor_iff.mp h𝒜
  let ℬ : Set (ℤ × C(Ω, EucSpace 1)) := Set.univ ×ˢ U
  have hℬ_bdd : IsBoundedNonaut Set.univ ℬ := isBoundedNonaut_iff.mpr
    ⟨2, 0, two_pos, fun _ _ u hu ↦ by
      have huU := mem_ideStateSet_iff.mp (mem_nonautFibre_iff.mp hu).2
      rw [Metric.mem_ball, dist_zero_right]
      refine ((ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ ?_).trans_lt one_lt_two
      rw [norm_euc1_eq_abs]; exact abs_le.mpr (huU x)⟩
  have hgen_id : ∀ s : ℕ, ∀ u ∈ U, genSol F (-1) (-1 - (s : ℤ)) u = u := fun s ↦ by
    induction s with
    | zero => intro u _; simp
    | succ s ih =>
      intro u hu
      rw [← genSol_process F (τ := -1 - ((s + 1 : ℕ) : ℤ)) (s := -1 - (s : ℤ)) (t := -1)
        (by omega) (by omega)]
      have heq : (-1 - (s : ℤ)) = (-1 - ((s + 1 : ℕ) : ℤ)) + 1 := by omega
      have hstep : genSol F (-1 - (s : ℤ)) (-1 - ((s + 1 : ℕ) : ℤ)) u = u := by
        nth_rw 1 [heq]; rw [genSol_succ_of_le F le_rfl, genSol_self, hF_eval _ u hu,
          ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
      rw [hstep, ih u hu]
  have hattr := (pullbackAttracts_iff.mp (h𝒜'.2.2.2.2 ℬ
    (fun ⟨_, _⟩ hx ↦ mem_extDomain_iff.mpr ⟨trivial, hx.2⟩) hℬ_bdd)) (-1) trivial
  have hconst : Tendsto (fun _ : ℕ ↦
      Metric.hausdorffESemidist U (nonautFibre 𝒜star (-1))) atTop (𝓝 0) :=
    hattr.congr fun s ↦ by
      have himg : genSol F (-1) (-1 - (s : ℤ)) '' nonautFibre ℬ (-1 - (s : ℤ)) = U := by
        ext v; simp only [mem_image, mem_nonautFibre_iff, ℬ, mem_prod, mem_univ, true_and]
        exact ⟨fun ⟨u, hu, huv⟩ ↦ by rwa [← huv, hgen_id s u hu],
          fun hv ↦ ⟨v, hv, hgen_id s v hv⟩⟩
      rw [himg]
  have hcpct_fib : IsCompact (nonautFibre 𝒜star (-1)) :=
    (isFibreCompact_iff.mp h𝒜'.2.2.1) (-1) trivial
  exact not_isCompact_ideStateSet_Icc (hcpct_fib.of_isClosed_subset (isClosed_ideStateSet hZ_cl)
    (hcpct_fib.isClosed.hausdorffESemidist_eq_zero_iff.mp
      (tendsto_nhds_unique tendsto_const_nhds hconst)))

end IdeSingleTimeCounterexample

/-! ### Spatial Beverton–Holt integrodifference equation -/

/-- Maximum spatial growth rate $\alpha_t := \sup_{x \in \Omega} a_t(x)$. -/
noncomputable def spatialBevertonHoltMaxRate {Ω : Type*} [TopologicalSpace Ω]
    (a_t : C(Ω, ℝ)) : ℝ := ⨆ x : Ω, a_t x
lemma spatialBevertonHoltMaxRate_def {Ω : Type*} [TopologicalSpace Ω] (a_t : C(Ω, ℝ)) :
    spatialBevertonHoltMaxRate a_t = ⨆ x : Ω, a_t x := by rfl
lemma le_spatialBevertonHoltMaxRate {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    (a_t : C(Ω, ℝ)) (x : Ω) : a_t x ≤ spatialBevertonHoltMaxRate a_t :=
  le_ciSup (isCompact_range a_t.continuous).bddAbove x
lemma spatialBevertonHoltMaxRate_pos {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [Nonempty Ω] {a_t : C(Ω, ℝ)} (ha : ∀ x : Ω, 0 < a_t x) : 0 < spatialBevertonHoltMaxRate a_t :=
  let x₀ := Classical.arbitrary Ω
  (ha x₀).trans_le (le_spatialBevertonHoltMaxRate a_t x₀)
lemma exists_eq_spatialBevertonHoltMaxRate {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [Nonempty Ω] (a_t : C(Ω, ℝ)) : ∃ x₀ : Ω, a_t x₀ = spatialBevertonHoltMaxRate a_t := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty a_t.continuous.continuousOn
  exact ⟨x₀, le_antisymm (le_spatialBevertonHoltMaxRate a_t x₀)
    (ciSup_le fun x ↦ hx₀ (mem_univ x))⟩

/-- Spatial Beverton--Holt Nemytskii reaction $(1 - \vartheta) \frac{a_t(x) z_0}{1 + z_0} e_0$. -/
noncomputable def spatialBevertonHoltG {Ω : Type*} [TopologicalSpace Ω] (ϑ : ℝ) (a_t : C(Ω, ℝ))
    (x : Ω) (z : EucSpace 1) : EucSpace 1 :=
  EuclideanSpace.single (0 : Fin 1) ((1 - ϑ) * a_t x * z 0 / (1 + z 0))
lemma spatialBevertonHoltG_def {Ω : Type*} [TopologicalSpace Ω] (ϑ : ℝ) (a_t : C(Ω, ℝ)) (x : Ω)
    (z : EucSpace 1) : spatialBevertonHoltG ϑ a_t x z =
      EuclideanSpace.single (0 : Fin 1) ((1 - ϑ) * a_t x * z 0 / (1 + z 0)) := by rfl
@[simp] lemma spatialBevertonHoltG_apply_zero {Ω : Type*} [TopologicalSpace Ω] (ϑ : ℝ)
    (a_t : C(Ω, ℝ)) (x : Ω) (z : EucSpace 1) :
    spatialBevertonHoltG ϑ a_t x z 0 = (1 - ϑ) * a_t x * z 0 / (1 + z 0) := by
  simp [spatialBevertonHoltG_def]

/-- Spatial Beverton--Holt dispersal kernel $\vartheta k(x, y) \frac{a_t(y) z_0}{1 + z_0} e_0$. -/
noncomputable def spatialBevertonHoltK {Ω : Type*} [TopologicalSpace Ω] (ϑ : ℝ) (a_t : C(Ω, ℝ))
    (k : C(Ω × Ω, ℝ)) (x y : Ω) (z : EucSpace 1) : EucSpace 1 :=
  EuclideanSpace.single (0 : Fin 1) (ϑ * k (x, y) * a_t y * z 0 / (1 + z 0))
lemma spatialBevertonHoltK_def {Ω : Type*} [TopologicalSpace Ω] (ϑ : ℝ) (a_t : C(Ω, ℝ))
    (k : C(Ω × Ω, ℝ)) (x y : Ω) (z : EucSpace 1) : spatialBevertonHoltK ϑ a_t k x y z =
      EuclideanSpace.single (0 : Fin 1) (ϑ * k (x, y) * a_t y * z 0 / (1 + z 0)) := by rfl
@[simp] lemma spatialBevertonHoltK_apply_zero {Ω : Type*} [TopologicalSpace Ω] (ϑ : ℝ)
    (a_t : C(Ω, ℝ)) (k : C(Ω × Ω, ℝ)) (x y : Ω) (z : EucSpace 1) :
    spatialBevertonHoltK ϑ a_t k x y z 0 = ϑ * k (x, y) * a_t y * z 0 / (1 + z 0) := by
  simp [spatialBevertonHoltK_def]

/-- Dominating kernel majorant $\kappa_t(x, y) := \vartheta \alpha_t k(x, y)$ for the spatial
Beverton--Holt dispersal operator. -/
noncomputable def spatialBevertonHoltKappa {Ω : Type*} [TopologicalSpace Ω] (ϑ : ℝ)
    (a_t : C(Ω, ℝ)) (k : C(Ω × Ω, ℝ)) (x y : Ω) : ℝ :=
  ϑ * spatialBevertonHoltMaxRate a_t * k (x, y)
lemma spatialBevertonHoltKappa_def {Ω : Type*} [TopologicalSpace Ω] (ϑ : ℝ) (a_t : C(Ω, ℝ))
    (k : C(Ω × Ω, ℝ)) (x y : Ω) :
    spatialBevertonHoltKappa ϑ a_t k x y = ϑ * spatialBevertonHoltMaxRate a_t * k (x, y) := by rfl
@[simp] lemma spatialBevertonHoltKappa_apply {Ω : Type*} [TopologicalSpace Ω] (ϑ : ℝ)
    (a_t : C(Ω, ℝ)) (k : C(Ω × Ω, ℝ)) (x y : Ω) :
    spatialBevertonHoltKappa ϑ a_t k x y = ϑ * spatialBevertonHoltMaxRate a_t * k (x, y) := by rfl

/-- Right-hand side `ideRhs` specialized to the spatial Beverton--Holt integrodifference equation
on $Z = \mathbb{R}_+$. -/
noncomputable abbrev spatialBevertonHoltRhs {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    (μ : Measure Ω) (ϑ : ℝ) (a : ℤ → C(Ω, ℝ)) (k : C(Ω × Ω, ℝ)) :
    ℤ → C(Ω, EucSpace 1) → C(Ω, EucSpace 1) :=
  ideRhs μ (fun s ↦ spatialBevertonHoltG ϑ (a s)) (fun s ↦ spatialBevertonHoltK ϑ (a s) k)
    {z : EucSpace 1 | 0 ≤ z 0}

section SpatialBevertonHolt

private lemma bhG_eq_clm {Ω : Type*} [TopologicalSpace Ω] (ϑ : ℝ) (a_t : C(Ω, ℝ)) (x : Ω)
    (z : EucSpace 1) :
    spatialBevertonHoltG ϑ a_t x z = euc1CLM ((1 - ϑ) * a_t x * z 0 / (1 + z 0)) :=
  (euc1CLM_eq_single _).symm
private lemma bhK_eq_clm {Ω : Type*} [TopologicalSpace Ω] (ϑ : ℝ) (a_t : C(Ω, ℝ))
    (k : C(Ω × Ω, ℝ)) (x y : Ω) (z : EucSpace 1) :
    spatialBevertonHoltK ϑ a_t k x y z = euc1CLM (ϑ * k (x, y) * a_t y * z 0 / (1 + z 0)) :=
  (euc1CLM_eq_single _).symm
private lemma bhScalar_bounds {u : ℝ} (hu : 0 ≤ u) : 0 ≤ u / (1 + u) ∧ u / (1 + u) ≤ 1 :=
  ⟨div_nonneg hu (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩
private lemma bhScalar_sub {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u / (1 + u) - v / (1 + v) = (u - v) / ((1 + u) * (1 + v)) := by
  have hu1 : 1 + u ≠ 0 := by linarith
  have hv1 : 1 + v ≠ 0 := by linarith
  field_simp; ring
private lemma abs_bhScalar_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |u / (1 + u) - v / (1 + v)| ≤ |u - v| := by
  rw [bhScalar_sub hu hv, abs_div, abs_of_pos (by positivity : 0 < (1 + u) * (1 + v))]
  exact div_le_self (abs_nonneg _) (by nlinarith)

/-- Strict monotonicity of $z \mapsto a_t(x) z / (1 + z)$ on $[0, \infty)$ when $a_t(x) > 0$. -/
theorem spatialBevertonHolt_rate_strictMono {Ω : Type*} [TopologicalSpace Ω] {a_t : C(Ω, ℝ)}
    {x : Ω} (ha : 0 < a_t x) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    a_t x * u / (1 + u) < a_t x * v / (1 + v) := by
  have hdiff : v / (1 + v) - u / (1 + u) > 0 :=
    (bhScalar_sub (hu.trans huv.le) hu).symm ▸
      div_pos (sub_pos.mpr huv) (by nlinarith : (0 : ℝ) < (1 + v) * (1 + u))
  simpa only [mul_div_assoc] using mul_lt_mul_of_pos_left (sub_pos.mp hdiff) ha

variable {Ω : Type*} [PseudoMetricSpace Ω] [CompactSpace Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

omit [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [IsFiniteMeasure μ] in
/-- Boundedness and uniform Lipschitz regularity `HypH1` on $Z = \mathbb{R}_+$ for
`spatialBevertonHoltG`. -/
theorem spatialBevertonHolt_hypH1 {ϑ : ℝ} (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1) {a_t : C(Ω, ℝ)}
    (ha : ∀ x : Ω, 0 < a_t x) : HypH1 (spatialBevertonHoltG ϑ a_t) {z : EucSpace 1 | 0 ≤ z 0}
      ((1 - ϑ) * spatialBevertonHoltMaxRate a_t) ((1 - ϑ) * spatialBevertonHoltMaxRate a_t) := by
  have h1ϑ : 0 ≤ 1 - ϑ := sub_nonneg.mpr hϑ.2
  have hγ_nn : 0 ≤ (1 - ϑ) * spatialBevertonHoltMaxRate a_t :=
    mul_nonneg h1ϑ (spatialBevertonHoltMaxRate_pos ha).le
  refine hypH1_iff.mpr ⟨fun z _ ↦ ?_, hγ_nn, hγ_nn, fun x z hz ↦ ?_, fun x z hz z' hz' ↦ ?_⟩
  · simp only [bhG_eq_clm]; exact euc1CLM.continuous.comp
      (((continuous_const.mul a_t.continuous).mul continuous_const).div_const (1 + z 0))
  · have hz0 : 0 ≤ z 0 := hz
    rw [bhG_eq_clm, norm_euc1CLM, abs_of_nonneg
      (div_nonneg (mul_nonneg (mul_nonneg h1ϑ (ha x).le) hz0) (by linarith)),
      show (1 - ϑ) * a_t x * z 0 / (1 + z 0) = (1 - ϑ) * a_t x * (z 0 / (1 + z 0)) by ring]
    exact (mul_le_mul_of_nonneg_left (bhScalar_bounds hz0).2 (mul_nonneg h1ϑ (ha x).le)).trans
      (by simpa using mul_le_mul_of_nonneg_left (le_spatialBevertonHoltMaxRate a_t x) h1ϑ)
  · have hz0 : 0 ≤ z 0 := hz; have hz'0 : 0 ≤ z' 0 := hz'
    rw [bhG_eq_clm, bhG_eq_clm, ← map_sub, norm_euc1CLM, norm_euc1_eq_abs (z - z'),
      show (1 - ϑ) * a_t x * z 0 / (1 + z 0) - (1 - ϑ) * a_t x * z' 0 / (1 + z' 0) =
        (1 - ϑ) * a_t x * (z 0 / (1 + z 0) - z' 0 / (1 + z' 0)) by ring,
      abs_mul, abs_of_nonneg (mul_nonneg h1ϑ (ha x).le)]
    exact (mul_le_mul_of_nonneg_left (abs_bhScalar_sub_le hz0 hz'0)
      (mul_nonneg h1ϑ (ha x).le)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_spatialBevertonHoltMaxRate a_t x) h1ϑ) (abs_nonneg _))

/-- Carathéodory regularity and uniform $L^1$-equicontinuity `HypH2` on $Z = \mathbb{R}_+$ for
`spatialBevertonHoltK`. -/
theorem spatialBevertonHolt_hypH2 {ϑ : ℝ} (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1) {a_t : C(Ω, ℝ)}
    (ha : ∀ x : Ω, 0 < a_t x) {k : C(Ω × Ω, ℝ)} :
    HypH2 μ (spatialBevertonHoltK ϑ a_t k) {z : EucSpace 1 | 0 ≤ z 0} := by
  let Z : Set (EucSpace 1) := {z : EucSpace 1 | 0 ≤ z 0}
  have hα_pos : 0 < spatialBevertonHoltMaxRate a_t := spatialBevertonHoltMaxRate_pos ha
  refine hypH2_iff.mpr
    ⟨fun x z _ ↦ ?_, Filter.Eventually.of_forall fun y x ↦ ?_, fun r _ ε hε ↦ ?_⟩
  · simp only [bhK_eq_clm]; exact (euc1CLM.continuous.comp ((((continuous_const.mul
      (k.continuous.comp (continuous_const.prodMk continuous_id))).mul a_t.continuous).mul
      continuous_const).div_const (1 + z 0))).measurable
  · simp only [bhK_eq_clm]; exact euc1CLM.continuous.comp_continuousOn (ContinuousOn.div
      (continuous_const.mul (EuclideanSpace.proj 0).continuous).continuousOn
      (continuous_const.add (EuclideanSpace.proj 0).continuous).continuousOn
      fun z hz ↦ by have hz0 : 0 ≤ z 0 := hz; linarith)
  · let D : ℝ := 2 * (spatialBevertonHoltMaxRate a_t + 1) * (μ.real Set.univ + 1)
    have hD_pos : 0 < D := by positivity
    rcases Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous k.continuous) (ε / D) (div_pos hε hD_pos)
      with ⟨δ, hδ, hk_uc⟩
    refine ⟨δ, hδ, fun x x₀ hx ↦ ?_⟩
    let M : ℝ := spatialBevertonHoltMaxRate a_t * (ε / D)
    let f : Ω → ℝ := fun y ↦ sSup ((fun z ↦ ‖spatialBevertonHoltK ϑ a_t k x y z -
      spatialBevertonHoltK ϑ a_t k x₀ y z‖) '' (Z ∩ Metric.closedBall 0 r))
    have hf_le : ∀ y : Ω, f y ≤ M := fun y ↦ by
      rcases (Z ∩ Metric.closedBall 0 r).eq_empty_or_nonempty with hemp | hne
      · simp [f, hemp, show (0 : ℝ) ≤ M by positivity]
      · refine csSup_le (hne.image _) ?_; rintro _ ⟨z, hz, rfl⟩; dsimp only
        have hz0 : 0 ≤ z 0 := hz.1
        have hk_lt : |k (x, y) - k (x₀, y)| ≤ ε / D := by
          simpa [Real.dist_eq] using
            (hk_uc (by simpa [Prod.dist_eq, max_eq_left dist_nonneg] using hx)).le
        rw [bhK_eq_clm, bhK_eq_clm, ← map_sub, norm_euc1CLM,
          show ϑ * k (x, y) * a_t y * z 0 / (1 + z 0) -
              ϑ * k (x₀, y) * a_t y * z 0 / (1 + z 0) =
            ϑ * (k (x, y) - k (x₀, y)) * (a_t y * (z 0 / (1 + z 0))) by ring,
          abs_mul, abs_mul, abs_of_nonneg hϑ.1,
          abs_of_nonneg (mul_nonneg (ha y).le (bhScalar_bounds hz0).1)]
        exact (mul_le_mul (mul_le_mul hϑ.2 hk_lt (abs_nonneg _) zero_le_one)
          (mul_le_mul (le_spatialBevertonHoltMaxRate a_t y) (bhScalar_bounds hz0).2
            (bhScalar_bounds hz0).1 hα_pos.le)
          (mul_nonneg (ha y).le (bhScalar_bounds hz0).1) (by positivity)).trans_eq
          (by dsimp [M]; ring)
    by_cases hint : Integrable f μ
    · have hint_le : ∫ y, f y ∂μ ≤ μ.real Set.univ * M :=
        (integral_mono hint (integrable_const M) hf_le).trans_eq (by simp [integral_const])
      have hlt1 : (μ.real Set.univ * spatialBevertonHoltMaxRate a_t) / D < 1 := by
        rw [div_lt_one hD_pos]; dsimp [D]; nlinarith [ENNReal.toReal_nonneg (a := μ Set.univ)]
      refine hint_le.trans_lt ?_
      rw [show μ.real Set.univ * M =
        ((μ.real Set.univ * spatialBevertonHoltMaxRate a_t) / D) * ε by dsimp [M]; ring]
      exact (mul_lt_mul_of_pos_right hlt1 hε).trans_eq (one_mul ε)
    · change ∫ y, f y ∂μ < ε; rw [integral_undef hint]; exact hε

/-- Integrable majorant condition `HypH3` and uniform integral bound on $Z = \mathbb{R}_+$ for
`spatialBevertonHoltK`. -/
theorem spatialBevertonHolt_hypH3 {ϑ : ℝ} (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1) {a_t : C(Ω, ℝ)}
    (ha : ∀ x : Ω, 0 < a_t x) {k : C(Ω × Ω, ℝ)} (hk_pos : ∀ p : Ω × Ω, 0 < k p) :
    HypH3 μ (spatialBevertonHoltK ϑ a_t k) {z : EucSpace 1 | 0 ≤ z 0}
      (spatialBevertonHoltKappa ϑ a_t k) ∧
      urysohnBound μ (spatialBevertonHoltKappa ϑ a_t k) ≤
        μ.real Set.univ * (ϑ * spatialBevertonHoltMaxRate a_t * ⨆ p : Ω × Ω, k p) := by
  have hα_pos : 0 < spatialBevertonHoltMaxRate a_t := spatialBevertonHoltMaxRate_pos ha
  let Kmax : ℝ := ⨆ p : Ω × Ω, k p
  have hκ_nn : ∀ x y : Ω, 0 ≤ spatialBevertonHoltKappa ϑ a_t k x y := fun x y ↦
    mul_nonneg (mul_nonneg hϑ.1 hα_pos.le) (hk_pos (x, y)).le
  have hκ_le : ∀ x y : Ω, spatialBevertonHoltKappa ϑ a_t k x y ≤
      ϑ * spatialBevertonHoltMaxRate a_t * Kmax := fun x y ↦
    mul_le_mul_of_nonneg_left (le_ciSup (isCompact_range k.continuous).bddAbove (x, y))
      (mul_nonneg hϑ.1 hα_pos.le)
  have hκ_int : ∀ x : Ω, Integrable (fun y ↦ spatialBevertonHoltKappa ϑ a_t k x y) μ := fun x ↦
    (integrable_const (ϑ * spatialBevertonHoltMaxRate a_t * Kmax)).mono'
      (continuous_const.mul (k.continuous.comp
        (continuous_const.prodMk continuous_id))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (hκ_nn x y)]; exact hκ_le x y)
  have hint_bound : ∀ x : Ω, ∫ y, spatialBevertonHoltKappa ϑ a_t k x y ∂μ ≤
      μ.real Set.univ * (ϑ * spatialBevertonHoltMaxRate a_t * Kmax) := fun x ↦
    (integral_mono (hκ_int x) (integrable_const _) (hκ_le x)).trans_eq (by simp [integral_const])
  refine ⟨hypH3_iff.mpr ⟨hκ_nn, hκ_int, ⟨_, by rintro _ ⟨x, rfl⟩; exact hint_bound x⟩,
    Filter.Eventually.of_forall fun y x z hz ↦ ?_⟩,
    by rw [urysohnBound_def]; exact ciSup_le hint_bound⟩
  have hz0 : 0 ≤ z 0 := hz
  rw [bhK_eq_clm, norm_euc1CLM, abs_of_nonneg
    (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hϑ.1 (hk_pos (x, y)).le) (ha y).le) hz0)
      (by linarith)),
    show ϑ * k (x, y) * a_t y * z 0 / (1 + z 0) =
      (ϑ * a_t y) * (k (x, y) * (z 0 / (1 + z 0))) by ring, spatialBevertonHoltKappa_def]
  simpa only [mul_one] using mul_le_mul
    (mul_le_mul_of_nonneg_left (le_spatialBevertonHoltMaxRate a_t y) hϑ.1)
    (mul_le_mul_of_nonneg_left (bhScalar_bounds hz0).2 (hk_pos (x, y)).le)
    (mul_nonneg (hk_pos (x, y)).le (bhScalar_bounds hz0).1) (mul_nonneg hϑ.1 hα_pos.le)

/-- Pointwise evaluation of `spatialBevertonHoltRhs` on $U = C(\Omega, \mathbb{R}_+)$. -/
theorem spatialBevertonHolt_ideRhs_apply {ϑ : ℝ} (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1) {a : ℤ → C(Ω, ℝ)}
    {t : ℤ} (ha : ∀ x : Ω, 0 < a t x) {k : C(Ω × Ω, ℝ)} (hk_pos : ∀ p : Ω × Ω, 0 < k p)
    {u : C(Ω, EucSpace 1)} (hu : u ∈ ideStateSet Ω {z : EucSpace 1 | 0 ≤ z 0}) (x : Ω) :
    spatialBevertonHoltRhs μ ϑ a k t u x 0 = (1 - ϑ) * a t x * u x 0 / (1 + u x 0) +
      ϑ * ∫ y, k (x, y) * (a t y * u y 0 / (1 + u y 0)) ∂μ := by
  have hu_pt : ∀ y : Ω, 0 ≤ u y 0 := fun y ↦ mem_ideStateSet_iff.mp hu y
  rw [ideRhs_apply, nemytskiiOp_apply_of_mem (spatialBevertonHolt_hypH1 hϑ ha) hu x,
    urysohnOp_apply_of_mem (spatialBevertonHolt_hypH2 hϑ ha)
      (spatialBevertonHolt_hypH3 hϑ ha hk_pos).1 hu x,
    PiLp.add_apply, spatialBevertonHoltG_apply_zero]; congr 1
  let φ : Ω → ℝ := fun y ↦ k (x, y) * (a t y * u y 0 / (1 + u y 0))
  have hφ_cont : Continuous φ :=
    (k.continuous.comp (continuous_const.prodMk continuous_id)).mul
      ((a t).continuous.mul ((EuclideanSpace.proj 0).continuous.comp u.continuous) |>.div
        (continuous_const.add ((EuclideanSpace.proj 0).continuous.comp u.continuous))
        fun y ↦ by linarith [hu_pt y])
  have hφ_int : Integrable φ μ := by
    refine (integrable_const ((⨆ p : Ω × Ω, k p) * spatialBevertonHoltMaxRate (a t))).mono'
      hφ_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
    have huy := hu_pt y
    rw [Real.norm_of_nonneg (mul_nonneg (hk_pos (x, y)).le
      (div_nonneg (mul_nonneg (ha y).le huy) (by linarith)))]
    dsimp [φ]; rw [show a t y * u y 0 / (1 + u y 0) = a t y * (u y 0 / (1 + u y 0)) by ring]
    have hk_le : k (x, y) ≤ ⨆ p : Ω × Ω, k p :=
      le_ciSup (isCompact_range k.continuous).bddAbove (x, y)
    have ha_le : a t y * (u y 0 / (1 + u y 0)) ≤ spatialBevertonHoltMaxRate (a t) := by
      simpa using mul_le_mul (le_spatialBevertonHoltMaxRate (a t) y) (bhScalar_bounds huy).2
        (bhScalar_bounds huy).1 (spatialBevertonHoltMaxRate_pos ha).le
    exact mul_le_mul hk_le ha_le (mul_nonneg (ha y).le (bhScalar_bounds huy).1)
      ((hk_pos (x, y)).le.trans hk_le)
  have hk_clm : (fun y : Ω ↦ spatialBevertonHoltK ϑ (a t) k x y (u y)) =
      fun y ↦ euc1CLM (ϑ * φ y) := by
    ext y i; rw [euc1CLM_eq_single, spatialBevertonHoltK_def]; dsimp [φ]; congr 1; ring
  rw [hk_clm, euc1CLM.integral_comp_comm (hφ_int.const_mul ϑ), euc1CLM_apply_zero,
    integral_const_mul]

/-- Forward invariance $\mathscr{F}_t(U) \subseteq U$ for the spatial Beverton--Holt
integrodifference equation. -/
theorem spatialBevertonHolt_mapsTo {ϑ : ℝ} (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1) {a : ℤ → C(Ω, ℝ)}
    {t : ℤ} (ha : ∀ x : Ω, 0 < a t x) {k : C(Ω × Ω, ℝ)} (hk_pos : ∀ p : Ω × Ω, 0 < k p) :
    MapsTo (spatialBevertonHoltRhs μ ϑ a k t) (ideStateSet Ω {z : EucSpace 1 | 0 ≤ z 0})
      (ideStateSet Ω {z : EucSpace 1 | 0 ≤ z 0}) := fun u hu ↦
  mem_ideStateSet_iff.mpr fun x ↦ by
    change 0 ≤ spatialBevertonHoltRhs μ ϑ a k t u x 0
    rw [spatialBevertonHolt_ideRhs_apply hϑ ha hk_pos hu x]
    have hux : 0 ≤ u x 0 := mem_ideStateSet_iff.mp hu x
    refine add_nonneg (div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hϑ.2) (ha x).le) hux)
      (by linarith)) (mul_nonneg hϑ.1 (integral_nonneg fun y ↦ ?_))
    have huy : 0 ≤ u y 0 := mem_ideStateSet_iff.mp hu y
    exact mul_nonneg (hk_pos (x, y)).le (div_nonneg (mul_nonneg (ha y).le huy) (by linarith))

omit [CompactSpace Ω] [Nonempty Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  [IsFiniteMeasure μ] in
private lemma spatialBevertonHolt_prod_eq (ϑ : ℝ) (a : ℤ → C(Ω, ℝ)) (T : ℤ) (n : ℕ) :
    ∏ s ∈ Finset.Ico (T - (n : ℤ)) T, ((1 - ϑ) * spatialBevertonHoltMaxRate (a s)) =
      (1 - ϑ) ^ n * ∏ s ∈ Finset.Ico (T - (n : ℤ)) T, spatialBevertonHoltMaxRate (a s) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Int.card_Ico,
    show (T - (T - (n : ℤ))).toNat = n by omega]

/-- Existence and uniqueness of a bounded pullback attractor $\mathcal{A}^\star \subseteq
\mathcal{A}$ for the spatial Beverton--Holt integrodifference equation with
$\vartheta \in [0, 1]$. -/
theorem spatialBevertonHolt_pullbackAttractor {I : Set ℤ} (hI : IsDiscreteInterval I)
    (hbot : IsUnboundedBelow I) {ϑ : ℝ} (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1) {a : ℤ → C(Ω, ℝ)}
    (ha : ∀ t ∈ stepSet I, ∀ x : Ω, 0 < a t x) {k : C(Ω × Ω, ℝ)} (hk_pos : ∀ p : Ω × Ω, 0 < k p)
    (hbdd_α : BddAbove (Set.range fun t : stepSet I ↦ spatialBevertonHoltMaxRate (a t.1)))
    (hProd : ∀ T ∈ I, Tendsto (fun n : ℕ ↦ (1 - ϑ) ^ n *
      ∏ s ∈ Finset.Ico (T - (n : ℤ)) T, spatialBevertonHoltMaxRate (a s)) atTop (𝓝 0)) :
    let Z : Set (EucSpace 1) := {z : EucSpace 1 | 0 ≤ z 0}; let U := ideStateSet Ω Z
    let F := spatialBevertonHoltRhs μ ϑ a k
    let 𝒜 := ideAbsorbingSet I μ Z (fun s ↦ (1 - ϑ) * spatialBevertonHoltMaxRate (a s))
      (fun s ↦ spatialBevertonHoltKappa ϑ (a s) k)
    ∃ 𝒜star : Set (ℤ × C(Ω, EucSpace 1)), IsPullbackAttractor I (fun _ ↦ U) F 𝒜star ∧
      IsBoundedNonaut I 𝒜star ∧ 𝒜star ⊆ 𝒜 ∧ 𝒜star ⊆ I ×ˢ U ∧
      ∀ ℬ : Set (ℤ × C(Ω, EucSpace 1)),
        IsPullbackAttractor I (fun _ ↦ U) F ℬ → IsBoundedNonaut I ℬ → ℬ = 𝒜star := by
  intro Z U F 𝒜; rcases hbdd_α with ⟨M, hM⟩
  have h1ϑ : 0 ≤ 1 - ϑ := sub_nonneg.mpr hϑ.2
  have hbdd_γ : BddAbove ((fun s ↦ (1 - ϑ) * spatialBevertonHoltMaxRate (a s)) '' stepSet I) :=
    ⟨(1 - ϑ) * M, by
      rintro _ ⟨s, hs, rfl⟩; exact mul_le_mul_of_nonneg_left (hM ⟨⟨s, hs⟩, rfl⟩) h1ϑ⟩
  have hbdd_ρ : BddAbove ((fun s ↦
      urysohnBound μ (spatialBevertonHoltKappa ϑ (a s) k)) '' stepSet I) := by
    let Kmax : ℝ := ⨆ p : Ω × Ω, k p
    have hK_nn : 0 ≤ Kmax := (hk_pos (Classical.arbitrary (Ω × Ω))).le.trans
      (le_ciSup (isCompact_range k.continuous).bddAbove (Classical.arbitrary (Ω × Ω)))
    refine ⟨μ.real Set.univ * (ϑ * M * Kmax), ?_⟩; rintro _ ⟨s, hs, rfl⟩
    exact (spatialBevertonHolt_hypH3 (μ := μ) hϑ (ha s hs) hk_pos).2.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hM ⟨⟨s, hs⟩, rfl⟩) hϑ.1) hK_nn) ENNReal.toReal_nonneg)
  rcases thm52_ide_pullbackAttractor hI hbot ⟨0, by simp⟩
      (isClosed_Ici.preimage (EuclideanSpace.proj 0).continuous)
      (fun t ht ↦ spatialBevertonHolt_hypH1 hϑ (ha t ht))
      (fun t ht ↦ spatialBevertonHolt_hypH2 hϑ (ha t ht))
      (fun t ht ↦ (spatialBevertonHolt_hypH3 hϑ (ha t ht) hk_pos).1)
      hbdd_γ hbdd_ρ (fun t ht ↦ spatialBevertonHolt_mapsTo hϑ (ha t ht) hk_pos)
      (fun T hT ↦ (hProd T hT).congr fun n ↦ (spatialBevertonHolt_prod_eq ϑ a T n).symm)
    with ⟨𝒜star, hAtt, hBdd, hSub𝒜, hUniq⟩
  exact ⟨𝒜star, hAtt, hBdd, hSub𝒜, fun ⟨t, u⟩ hp ↦
    ⟨(mem_ideAbsorbingSet_iff.mp (hSub𝒜 hp)).1, (mem_ideAbsorbingSet_iff.mp (hSub𝒜 hp)).2.1⟩,
    hUniq⟩

omit [CompactSpace Ω] [Nonempty Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  [IsFiniteMeasure μ] in
/-- At $\vartheta = 1$, the spatial Beverton--Holt product vanishes in one step for every $T$. -/
theorem spatialBevertonHolt_tendsto_prod_of_eq_one (a : ℤ → C(Ω, ℝ)) (T : ℤ) :
    Tendsto (fun n : ℕ ↦ (1 - (1 : ℝ)) ^ n *
      ∏ s ∈ Finset.Ico (T - (n : ℤ)) T, spatialBevertonHoltMaxRate (a s)) atTop (𝓝 0) :=
  tendsto_atTop_of_eventually_const (i₀ := 1) fun _ hn ↦ by
    rw [sub_self, zero_pow (by omega), zero_mul]

/-- Existence and uniqueness of a bounded pullback attractor for the spatial Beverton--Holt
integrodifference equation with $\vartheta \in [0, 1)$ under single-time product convergence. -/
theorem spatialBevertonHolt_pullbackAttractor_of_lt_one {I : Set ℤ} (hI : IsDiscreteInterval I)
    (hbot : IsUnboundedBelow I) {ϑ : ℝ} (hϑ : ϑ ∈ Set.Ico (0 : ℝ) 1) {a : ℤ → C(Ω, ℝ)}
    (ha : ∀ t ∈ stepSet I, ∀ x : Ω, 0 < a t x) {k : C(Ω × Ω, ℝ)} (hk_pos : ∀ p : Ω × Ω, 0 < k p)
    (hbdd_α : BddAbove (Set.range fun t : stepSet I ↦ spatialBevertonHoltMaxRate (a t.1)))
    (hProd : ∃ T ∈ I, Tendsto (fun n : ℕ ↦ (1 - ϑ) ^ n *
      ∏ s ∈ Finset.Ico (T - (n : ℤ)) T, spatialBevertonHoltMaxRate (a s)) atTop (𝓝 0)) :
    let Z : Set (EucSpace 1) := {z : EucSpace 1 | 0 ≤ z 0}; let U := ideStateSet Ω Z
    let F := spatialBevertonHoltRhs μ ϑ a k
    let 𝒜 := ideAbsorbingSet I μ Z (fun s ↦ (1 - ϑ) * spatialBevertonHoltMaxRate (a s))
      (fun s ↦ spatialBevertonHoltKappa ϑ (a s) k)
    ∃ 𝒜star : Set (ℤ × C(Ω, EucSpace 1)), IsPullbackAttractor I (fun _ ↦ U) F 𝒜star ∧
      IsBoundedNonaut I 𝒜star ∧ 𝒜star ⊆ 𝒜 ∧ 𝒜star ⊆ I ×ˢ U ∧
      ∀ ℬ : Set (ℤ × C(Ω, EucSpace 1)),
        IsPullbackAttractor I (fun _ ↦ U) F ℬ → IsBoundedNonaut I ℬ → ℬ = 𝒜star := by
  rcases hProd with ⟨T₀, hT₀, hlim⟩
  have hall := forall_tendsto_prod_of_exists_pos hI
    (fun s hs ↦ mul_pos (sub_pos.mpr hϑ.2) (spatialBevertonHoltMaxRate_pos (ha s hs))) hT₀
    (hlim.congr fun n ↦ (spatialBevertonHolt_prod_eq ϑ a T₀ n).symm)
  exact spatialBevertonHolt_pullbackAttractor hI hbot ⟨hϑ.1, hϑ.2.le⟩ ha hk_pos hbdd_α
    fun T hT ↦ (hall T hT).congr fun n ↦ spatialBevertonHolt_prod_eq ϑ a T n

end SpatialBevertonHolt

/-! ### Concrete intended-domain instantiation on $[-\pi, \pi]$ -/

/-- Space- and time-dependent growth rate $a_t(x) := 3 - \sin(t x / 10)$ on $[-\pi, \pi]$. -/
noncomputable def spatialBevertonHoltExampleGrowthRate (t : ℤ) :
    C(Set.Icc (-Real.pi) Real.pi, ℝ) :=
  ⟨fun x ↦ 3 - Real.sin ((t : ℝ) * (x : ℝ) / 10), continuous_const.sub
    (Real.continuous_sin.comp ((continuous_const.mul continuous_subtype_val).div_const 10))⟩
@[simp] lemma spatialBevertonHoltExampleGrowthRate_apply (t : ℤ)
    (x : Set.Icc (-Real.pi) Real.pi) :
    spatialBevertonHoltExampleGrowthRate t x = 3 - Real.sin ((t : ℝ) * (x : ℝ) / 10) := by rfl

/-- Laplace dispersal kernel $k(x, y) := \frac{10}{2} \exp(-10 |x - y|)$ on $[-\pi, \pi]$. -/
noncomputable def spatialBevertonHoltLaplaceKernel :
    C(Set.Icc (-Real.pi) Real.pi × Set.Icc (-Real.pi) Real.pi, ℝ) :=
  ⟨fun p ↦ (10 / 2 : ℝ) * Real.exp (-10 * |(p.1 : ℝ) - (p.2 : ℝ)|),
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_abs.comp
      ((continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd)))))⟩
@[simp] lemma spatialBevertonHoltLaplaceKernel_apply
    (p : Set.Icc (-Real.pi) Real.pi × Set.Icc (-Real.pi) Real.pi) :
    spatialBevertonHoltLaplaceKernel p =
      (10 / 2 : ℝ) * Real.exp (-10 * |(p.1 : ℝ) - (p.2 : ℝ)|) := by rfl

/-- Concrete instantiation of the spatial Beverton--Holt integrodifference equation on
$\Omega = [-\pi, \pi]$ with restricted Lebesgue measure, $a_t(x) = 3 - \sin(t x / 10)$, and
Laplace kernel $k(x, y) = \frac{10}{2} e^{-10 |x - y|}$, establishing kernel hypotheses,
$\alpha_t \le 4$, and existence and uniqueness of a bounded pullback attractor on $\mathbb{Z}$ for
every $\vartheta \in (3/4, 1]$. -/
theorem spatialBevertonHolt_example_instantiation :
    let Ω := Set.Icc (-Real.pi) Real.pi
    let μ : Measure Ω := Measure.comap Subtype.val (volume : Measure ℝ)
    let Z : Set (EucSpace 1) := {z : EucSpace 1 | 0 ≤ z 0}; let U := ideStateSet Ω Z
    let a := spatialBevertonHoltExampleGrowthRate; let k := spatialBevertonHoltLaplaceKernel
    IsFiniteMeasure μ ∧ μ Set.univ = ENNReal.ofReal (2 * Real.pi) ∧
      (∀ t : ℤ, (∀ x : Ω, 0 < a t x) ∧ spatialBevertonHoltMaxRate (a t) ≤ 4) ∧
      BddAbove (Set.range fun t : stepSet (Set.univ : Set ℤ) ↦
        spatialBevertonHoltMaxRate (a t.1)) ∧ (∀ p : Ω × Ω, 0 < k p) ∧
      (∀ ϑ ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℤ,
        HypH1 (spatialBevertonHoltG ϑ (a t)) Z ((1 - ϑ) * spatialBevertonHoltMaxRate (a t))
            ((1 - ϑ) * spatialBevertonHoltMaxRate (a t)) ∧
          HypH2 μ (spatialBevertonHoltK ϑ (a t) k) Z ∧
          HypH3 μ (spatialBevertonHoltK ϑ (a t) k) Z (spatialBevertonHoltKappa ϑ (a t) k) ∧
          MapsTo (spatialBevertonHoltRhs μ ϑ a k t) U U) ∧
      (∀ ϑ ∈ Set.Ioc (3 / 4 : ℝ) 1,
        (∀ T ∈ (Set.univ : Set ℤ), Tendsto (fun n : ℕ ↦ (1 - ϑ) ^ n *
          ∏ s ∈ Finset.Ico (T - (n : ℤ)) T, spatialBevertonHoltMaxRate (a s)) atTop (𝓝 0)) ∧
        ∃ 𝒜star : Set (ℤ × C(Ω, EucSpace 1)),
          IsPullbackAttractor Set.univ (fun _ ↦ U) (spatialBevertonHoltRhs μ ϑ a k) 𝒜star ∧
            IsBoundedNonaut Set.univ 𝒜star ∧
            𝒜star ⊆ ideAbsorbingSet Set.univ μ Z
              (fun s ↦ (1 - ϑ) * spatialBevertonHoltMaxRate (a s))
              (fun s ↦ spatialBevertonHoltKappa ϑ (a s) k) ∧
            𝒜star ⊆ Set.univ ×ˢ U ∧
            ∀ ℬ : Set (ℤ × C(Ω, EucSpace 1)),
              IsPullbackAttractor Set.univ (fun _ ↦ U) (spatialBevertonHoltRhs μ ϑ a k) ℬ →
              IsBoundedNonaut Set.univ ℬ → ℬ = 𝒜star) := by
  intro Ω μ Z U a k
  have : IsFiniteMeasure μ := isFiniteMeasure_comap_volume_Icc (-Real.pi) Real.pi
  have : Nonempty Ω := ⟨⟨0, neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩⟩
  have hμ_univ : μ Set.univ = ENNReal.ofReal (2 * Real.pi) := by
    rw [comap_volume_Icc_univ, show Real.pi - -Real.pi = 2 * Real.pi by ring]
  have ha_pos : ∀ t : ℤ, ∀ x : Ω, 0 < a t x := fun t x ↦ by
    rw [spatialBevertonHoltExampleGrowthRate_apply]; linarith [Real.sin_le_one ((t : ℝ) * x / 10)]
  have ha_max_le : ∀ t : ℤ, spatialBevertonHoltMaxRate (a t) ≤ 4 := fun t ↦ ciSup_le fun x ↦ by
    rw [spatialBevertonHoltExampleGrowthRate_apply]
    linarith [Real.neg_one_le_sin ((t : ℝ) * x / 10)]
  have hbdd_α : BddAbove (Set.range fun t : stepSet (Set.univ : Set ℤ) ↦
      spatialBevertonHoltMaxRate (a t.1)) := ⟨4, by rintro _ ⟨t, rfl⟩; exact ha_max_le t.1⟩
  have hk_pos : ∀ p : Ω × Ω, 0 < k p := fun p ↦ by
    rw [spatialBevertonHoltLaplaceKernel_apply]; positivity
  refine ⟨‹IsFiniteMeasure μ›, hμ_univ, fun t ↦ ⟨ha_pos t, ha_max_le t⟩, hbdd_α, hk_pos,
    fun ϑ hϑ t ↦ ⟨spatialBevertonHolt_hypH1 hϑ (ha_pos t),
      spatialBevertonHolt_hypH2 hϑ (ha_pos t), (spatialBevertonHolt_hypH3 hϑ (ha_pos t) hk_pos).1,
      spatialBevertonHolt_mapsTo hϑ (ha_pos t) hk_pos⟩, fun ϑ hϑ ↦ ?_⟩
  have h1ϑ_nn : 0 ≤ 1 - ϑ := sub_nonneg.mpr hϑ.2
  have hProd : ∀ T ∈ (Set.univ : Set ℤ), Tendsto (fun n : ℕ ↦ (1 - ϑ) ^ n *
      ∏ s ∈ Finset.Ico (T - (n : ℤ)) T, spatialBevertonHoltMaxRate (a s)) atTop (𝓝 0) := by
    intro T _
    have hpow0 : Tendsto (fun n : ℕ ↦ ((1 - ϑ) * 4) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg h1ϑ_nn (by norm_num)) (by linarith [hϑ.1])
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow0
      (fun n ↦ mul_nonneg (pow_nonneg h1ϑ_nn n)
        (Finset.prod_nonneg fun s _ ↦ (spatialBevertonHoltMaxRate_pos (ha_pos s)).le)) fun n ↦ ?_
    have hprod_le : ∏ s ∈ Finset.Ico (T - (n : ℤ)) T, spatialBevertonHoltMaxRate (a s) ≤
        ∏ _ ∈ Finset.Ico (T - (n : ℤ)) T, (4 : ℝ) := by
      gcongr with s _
      · intro i _; exact (spatialBevertonHoltMaxRate_pos (ha_pos i)).le
      · exact ha_max_le s
    rw [Finset.prod_const, Int.card_Ico, show (T - (T - (n : ℤ))).toNat = n by omega] at hprod_le
    exact (mul_le_mul_of_nonneg_left hprod_le (pow_nonneg h1ϑ_nn n)).trans_eq
      (mul_pow (1 - ϑ) 4 n).symm
  exact ⟨hProd, spatialBevertonHolt_pullbackAttractor isDiscreteInterval_univ
    isUnboundedBelow_univ ⟨by linarith [hϑ.1], hϑ.2⟩ (fun t _ ↦ ha_pos t) hk_pos hbdd_α hProd⟩

end Papers.arxiv_2205_05556

end
