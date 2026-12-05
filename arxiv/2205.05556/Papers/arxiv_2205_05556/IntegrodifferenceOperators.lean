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

public import Papers.arxiv_2205_05556.IntegrodifferenceKernels

/-!
# Right-Hand Sides and Dissipativity for Integrodifference Equations

Predecessor step-index shifts, additive integrodifference right-hand sides, and forward and
pullback dissipativity theorems from Section 5 of `arXiv:2205.05556v1`, formalized under standard
Lean axioms and re-exporting `Papers.arxiv_2205_05556.IntegrodifferenceKernels`.

## Main declarations

* `Papers.arxiv_2205_05556.ideStepIndex`: predecessor index $t^\ast = t - 1$ for non-minimal
  $t \in \mathbb{I}$ (and $t^\ast = t$ otherwise).
* `Papers.arxiv_2205_05556.ideRhs`: additive integrodifference right-hand side
  $\mathscr{F}_t(u) = \mathscr{G}_t(u) + \mathscr{K}_t(u)$.
* `Papers.arxiv_2205_05556.prop_ide_dissipativity`: forward and uniform pullback absorption
  with absorption time $S = 1$ for additive integrodifference equations.
* `Papers.arxiv_2205_05556.prop_urysohn_ide_dissipativity`: compact-fibred forward absorption
  with absorption time $S = 2$ for pure Urysohn integrodifference equations.

## Source correspondence

* `ForwardPullbackDynamics.tex`, Section 5:
  * Additive integrodifference equation (, L1172--1181) and step index $t^\ast$
    (L1256--1260, L1350--1354): `ideStepIndex`, `ideRhs`.
  * Proposition 5.1 (, L1246--1279): `prop_ide_dissipativity`.
  * Pure Urysohn integrodifference equation (, L1325--1333) and Proposition 5.4
    (, L1346--1375): `prop_urysohn_ide_dissipativity`.

## Formalization Notes

* Proposition 5.4 (, L1349) defines the absorbing fibres via the open ball
  $\overline{\mathscr{K}_{t^\ast}(U \cap B_R(0))}$, whereas `norm_urysohnOp_le`
  provides only the non-strict bound $\|\mathscr{K}_t(u)\|_0 \le \rho_t \le R$. The theorem
  `prop_urysohn_ide_dissipativity` replaces $B_R(0)$ by `Metric.closedBall 0 R` ($\bar B_R(0)$);
  a refutation of the open-ball formulation (`prop54_openBall_counterexample`) is formalized in
  `Papers.arxiv_2205_05556.UrysohnCounterexamples` (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2205_05556

open Set Filter Topology Bornology MeasureTheory

/-! ### Step-index shifting, right-hand side, and dissipativity -/

/-- Predecessor index $t^\ast := t - 1$ if $\exists s \in \mathbb{I},\, s < t$, else $t$. -/
noncomputable def ideStepIndex (I : Set ℤ) (t : ℤ) : ℤ :=
  let := Classical.propDecidable
  if ∃ s ∈ I, s < t then t - 1 else t

lemma ideStepIndex_def (I : Set ℤ) (t : ℤ) : ideStepIndex I t =
    let := Classical.propDecidable
    if ∃ s ∈ I, s < t then t - 1 else t := by rfl

lemma ideStepIndex_of_lt {I : Set ℤ} {s t : ℤ} (hs : s ∈ I) (hst : s < t) :
    ideStepIndex I t = t - 1 := by
  classical exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨s, hs, hst⟩ h

@[simp] lemma ideStepIndex_succ {I : Set ℤ} {t : ℤ} (ht : t ∈ I) :
    ideStepIndex I (t + 1) = t := by rw [ideStepIndex_of_lt ht (lt_add_one t)]; ring

lemma ideStepIndex_mem {I : Set ℤ} (hI : IsDiscreteInterval I) {t : ℤ} (ht : t ∈ I) :
    ideStepIndex I t ∈ I := by
  classical
  by_cases h : ∃ s ∈ I, s < t
  · rcases h with ⟨s, hs, hst⟩
    exact ideStepIndex_of_lt hs hst ▸ hI.mem_of_le_of_le hs ht (by omega) (by omega)
  · simp [ideStepIndex, h, ht]

lemma ideStepIndex_mem_stepSet {I : Set ℤ} (hI : IsDiscreteInterval I)
    (hne : (stepSet I).Nonempty) {t : ℤ} (ht : t ∈ I) : ideStepIndex I t ∈ stepSet I := by
  classical
  by_cases h : ∃ s ∈ I, s < t
  · rcases h with ⟨s, hs, hst⟩
    exact ideStepIndex_of_lt hs hst ▸ hI.mem_stepSet_of_lt hs ht (by omega) (by omega)
  · rcases hne with ⟨s₀, hs₀⟩; rw [mem_stepSet_iff] at hs₀
    have hle : t ≤ s₀ := by by_contra! hlt; exact h ⟨s₀, hs₀.1, hlt⟩
    rw [ideStepIndex, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
    exact hI.mem_stepSet_of_lt ht hs₀.2 le_rfl (by omega)

section IdeRhs
variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] {d : ℕ}

/-- Additive right-hand side $\mathscr{F}_t(u) := \mathscr{G}_t(u) + \mathscr{K}_t(u)$. -/
noncomputable def ideRhs (μ : Measure Ω) (g : ℤ → Ω → EucSpace d → EucSpace d)
    (k : ℤ → Ω → Ω → EucSpace d → EucSpace d) (Z : Set (EucSpace d))
    (t : ℤ) (u : C(Ω, EucSpace d)) : C(Ω, EucSpace d) :=
  nemytskiiOp (g t) Z u + urysohnOp μ (k t) Z u

lemma ideRhs_def (μ : Measure Ω) (g : ℤ → Ω → EucSpace d → EucSpace d)
    (k : ℤ → Ω → Ω → EucSpace d → EucSpace d) (Z : Set (EucSpace d))
    (t : ℤ) (u : C(Ω, EucSpace d)) :
    ideRhs μ g k Z t u = nemytskiiOp (g t) Z u + urysohnOp μ (k t) Z u := by rfl

@[simp] lemma ideRhs_apply (μ : Measure Ω) (g : ℤ → Ω → EucSpace d → EucSpace d)
    (k : ℤ → Ω → Ω → EucSpace d → EucSpace d) (Z : Set (EucSpace d))
    (t : ℤ) (u : C(Ω, EucSpace d)) (x : Ω) :
    ideRhs μ g k Z t u x = nemytskiiOp (g t) Z u x + urysohnOp μ (k t) Z u x := by rfl

end IdeRhs

section Dissipativity

private lemma norm_ideRhs_le {Ω : Type*} [PseudoMetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {d : ℕ} {μ : Measure Ω}
    {g : ℤ → Ω → EucSpace d → EucSpace d} {k : ℤ → Ω → Ω → EucSpace d → EucSpace d}
    {Z : Set (EucSpace d)} {κ : ℤ → Ω → Ω → ℝ} {γ ℓ : ℤ → ℝ} {t : ℤ}
    (hg : HypH1 (g t) Z (γ t) (ℓ t)) (hk2 : HypH2 μ (k t) Z) (hk3 : HypH3 μ (k t) Z (κ t))
    {u : C(Ω, EucSpace d)} (hu : u ∈ ideStateSet Ω Z) :
    ‖ideRhs μ g k Z t u‖ ≤ γ t + urysohnBound μ (κ t) :=
  (norm_add_le _ _).trans (add_le_add (norm_nemytskiiOp_le hg hu) (norm_urysohnOp_le hk2 hk3 hu))

/-- Dissipativity for the additive integrodifference equation: when $\gamma_t$ and $\rho_t$ are
bounded above on the step set of a discrete interval $\mathbb{I}$ and $\mathscr{F}_t$ maps $U$ to
$U$, the nonautonomous set $\mathcal{A} := \{(t, u) \in \mathbb{I} \times U : \|u\| \le
\gamma_{t^\ast} + \rho_{t^\ast}\}$ is closed-fibred, bounded, positively invariant, forward
absorbing (when $\mathbb{I}$ is unbounded above), and uniformly pullback absorbing (when
$\mathbb{I}$ is unbounded below) with absorption time $S = 1$. -/
theorem prop_ide_dissipativity {Ω : Type*} [PseudoMetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {d : ℕ} {μ : Measure Ω}
    {I : Set ℤ} (hI : IsDiscreteInterval I) {Z : Set (EucSpace d)} (hZ : IsClosed Z)
    {g : ℤ → Ω → EucSpace d → EucSpace d} {k : ℤ → Ω → Ω → EucSpace d → EucSpace d}
    {κ : ℤ → Ω → Ω → ℝ} {γ ℓ : ℤ → ℝ}
    (hg : ∀ t ∈ stepSet I, HypH1 (g t) Z (γ t) (ℓ t))
    (hk2 : ∀ t ∈ stepSet I, HypH2 μ (k t) Z) (hk3 : ∀ t ∈ stepSet I, HypH3 μ (k t) Z (κ t))
    (hbdd_γ : BddAbove ((fun t ↦ γ t) '' stepSet I))
    (hbdd_ρ : BddAbove ((fun t ↦ urysohnBound μ (κ t)) '' stepSet I))
    (hMaps : ∀ t ∈ stepSet I,
      MapsTo (ideRhs μ g k Z t) (ideStateSet Ω Z) (ideStateSet Ω Z)) :
    let U := ideStateSet Ω Z
    let F := ideRhs μ g k Z
    let 𝒜 := {p ∈ extDomain I (fun _ ↦ U) |
      ‖p.2‖ ≤ γ (ideStepIndex I p.1) + urysohnBound μ (κ (ideStepIndex I p.1))}
    IsFibreClosed I 𝒜 ∧ IsBoundedNonaut I 𝒜 ∧ IsPosInvariant I F 𝒜 ∧
      (IsUnboundedAbove I →
        (∀ τ ∈ I, ∀ ℬ ⊆ I ×ˢ U, IsBoundedNonaut I ℬ → ∀ s : ℕ, 1 ≤ s →
          genSol F (τ + s) τ '' nonautFibre ℬ τ ⊆ nonautFibre 𝒜 (τ + s)) ∧
        IsForwardAbsorbing I U F 𝒜) ∧
      (IsUnboundedBelow I →
        (∀ τ ∈ I, ∀ ℬ ⊆ extDomain I (fun _ ↦ U), IsBoundedNonaut I ℬ → ∀ s : ℕ, 1 ≤ s →
          genSol F τ (τ - s) '' nonautFibre ℬ (τ - s) ⊆ nonautFibre 𝒜 τ) ∧
        IsUniformlyPullbackAbsorbing I (fun _ ↦ U) F 𝒜 ∧
        IsPullbackAbsorbing I (fun _ ↦ U) F 𝒜) := by
  intro U F 𝒜
  have h𝒜_cl : IsFibreClosed I 𝒜 := isFibreClosed_iff.mpr fun t ht ↦ by
    have hfib : nonautFibre 𝒜 t = U ∩ Metric.closedBall 0
        (γ (ideStepIndex I t) + urysohnBound μ (κ (ideStepIndex I t))) := by
      ext u; simp [𝒜, mem_nonautFibre_iff, mem_extDomain_iff, ht, Metric.mem_closedBall,
        dist_zero_right]
    exact hfib ▸ (isClosed_ideStateSet hZ).inter Metric.isClosed_closedBall
  have h𝒜_bdd : IsBoundedNonaut I 𝒜 := by
    rw [isBoundedNonaut_iff]
    by_cases hstep : (stepSet I).Nonempty
    · rcases hbdd_γ, hbdd_ρ with ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩⟩
      refine ⟨max 1 (M₁ + M₂ + 1), 0, by positivity, fun t ht u hu ↦ ?_⟩
      rw [mem_nonautFibre_iff] at hu; rw [Metric.mem_ball, dist_zero_right]
      have hidx := ideStepIndex_mem_stepSet hI hstep ht
      exact hu.2.trans_lt ((add_le_add (hM₁ ⟨_, hidx, rfl⟩) (hM₂ ⟨_, hidx, rfl⟩)).trans_lt
        (by linarith [le_max_right 1 (M₁ + M₂ + 1)]))
    · rcases (isDiscreteInterval_iff.mp hI).1 with ⟨t₀, ht₀⟩
      have huniq : ∀ t ∈ I, t = t₀ := fun t ht ↦ by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hstep ⟨t, hI.mem_stepSet_of_lt ht ht₀ le_rfl hlt⟩
        · exact hstep ⟨t₀, hI.mem_stepSet_of_lt ht₀ ht le_rfl hgt⟩
      let R₀ := γ (ideStepIndex I t₀) + urysohnBound μ (κ (ideStepIndex I t₀))
      refine ⟨max 1 (R₀ + 1), 0, by positivity, fun t ht u hu ↦ ?_⟩
      rw [mem_nonautFibre_iff] at hu; rcases huniq t ht with rfl
      rw [Metric.mem_ball, dist_zero_right]
      exact hu.2.trans_lt (by linarith [le_max_right 1 (R₀ + 1)])
  have h𝒜_pos : IsPosInvariant I F 𝒜 := isPosInvariant_iff.mpr fun t ht ↦ by
    rintro _ ⟨u, hu, rfl⟩; have ht' := mem_stepSet_iff.mp ht
    have hu_ext := mem_extDomain_iff.mp (mem_nonautFibre_iff.mp hu).1
    refine mem_nonautFibre_iff.mpr ⟨mem_extDomain_iff.mpr ⟨ht'.2, hMaps t ht hu_ext.2⟩, ?_⟩
    rw [ideStepIndex_succ ht'.1]; exact norm_ideRhs_le (hg t ht) (hk2 t ht) (hk3 t ht) hu_ext.2
  refine ⟨h𝒜_cl, h𝒜_bdd, h𝒜_pos, fun htop ↦ ?_, fun hbot ↦ ?_⟩
  · have hfwd : ∀ τ ∈ I, ∀ ℬ ⊆ I ×ˢ U, IsBoundedNonaut I ℬ → ∀ s : ℕ, 1 ≤ s →
        genSol F (τ + s) τ '' nonautFibre ℬ τ ⊆ nonautFibre 𝒜 (τ + s) := by
      rintro τ hτ ℬ hℬ _ s hs _ ⟨u, hu, rfl⟩; rw [mem_nonautFibre_iff] at hu ⊢
      have hts := hI.add_nat_mem htop hτ s
      have hprev_I := hI.add_nat_mem htop hτ (s - 1)
      have hprev_step := hI.mem_stepSet_of_lt hτ hts (by omega : τ ≤ τ + ↑(s - 1)) (by omega)
      have hsol_prev := genSol_mem hI hMaps hτ hprev_I (by omega) (hℬ hu).2
      have hsucc : (τ + ((s - 1 : ℕ) : ℤ)) + 1 = τ + (s : ℤ) := by omega
      rw [← hsucc, genSol_succ_of_le F (by omega)]
      refine ⟨mem_extDomain_iff.mpr ⟨hsucc.symm ▸ hts, hMaps _ hprev_step hsol_prev⟩, ?_⟩
      dsimp only; rw [ideStepIndex_succ hprev_I]
      exact norm_ideRhs_le (hg _ hprev_step) (hk2 _ hprev_step) (hk3 _ hprev_step) hsol_prev
    exact ⟨hfwd, isForwardAbsorbing_iff.mpr ⟨fun _ hp ↦ ⟨(mem_extDomain_iff.mp hp.1).1,
      (mem_extDomain_iff.mp hp.1).2⟩, h𝒜_bdd, fun τ hτ ℬ hℬ hℬ_bdd ↦
        ⟨1, zero_lt_one, hfwd τ hτ ℬ hℬ hℬ_bdd⟩⟩⟩
  · have hpb : ∀ τ ∈ I, ∀ ℬ ⊆ extDomain I (fun _ ↦ U), IsBoundedNonaut I ℬ → ∀ s : ℕ, 1 ≤ s →
        genSol F τ (τ - s) '' nonautFibre ℬ (τ - s) ⊆ nonautFibre 𝒜 τ := by
      rintro τ hτ ℬ hℬ _ s hs _ ⟨u, hu, rfl⟩; rw [mem_nonautFibre_iff] at hu ⊢
      have hτs := hI.sub_nat_mem hbot hτ s
      have hprev_I := hI.sub_nat_mem hbot hτ 1
      have hprev_step : τ - 1 ∈ stepSet I := hI.mem_stepSet_of_lt hτs hτ (by omega) (by omega)
      have hu_U := (mem_extDomain_iff.mp (hℬ hu)).2
      have hsol_prev := genSol_mem hI hMaps hτs hprev_I (by omega) hu_U
      rw [show genSol F τ (τ - (s : ℤ)) u = genSol F ((τ - 1) + 1) (τ - s) u by
        rw [sub_add_cancel], genSol_succ_of_le F (by omega)]
      refine ⟨mem_extDomain_iff.mpr ⟨hτ, hMaps _ hprev_step hsol_prev⟩, ?_⟩
      rw [ideStepIndex_of_lt hprev_I (by omega)]
      exact norm_ideRhs_le (hg _ hprev_step) (hk2 _ hprev_step) (hk3 _ hprev_step) hsol_prev
    have hupb : IsUniformlyPullbackAbsorbing I (fun _ ↦ U) F 𝒜 :=
      isUniformlyPullbackAbsorbing_iff.mpr ⟨fun _ hp ↦ hp.1, h𝒜_bdd,
        fun ℬ hℬ hℬ_bdd ↦ ⟨1, zero_lt_one, fun τ hτ ↦ hpb τ hτ ℬ hℬ hℬ_bdd⟩⟩
    exact ⟨hpb, hupb, isPullbackAbsorbing_iff.mpr
      ⟨(isUniformlyPullbackAbsorbing_iff.mp hupb).1,
        (isUniformlyPullbackAbsorbing_iff.mp hupb).2.1, fun τ hτ ℬ hℬ hℬ_bdd ↦
          let ⟨S, hS, hsub⟩ := (isUniformlyPullbackAbsorbing_iff.mp hupb).2.2 ℬ hℬ hℬ_bdd
          ⟨S, hS, hsub τ hτ⟩⟩⟩

/-- Dissipativity for the pure Urysohn integrodifference equation: when $\rho_t$ is bounded above
on a discrete interval $\mathbb{I}$ with $R := \sup_{t \in \mathbb{I}} \rho_t$ and $\mathscr{K}_t$
maps $U$ to $U$, the nonautonomous set $\mathcal{A} := \{(t, u) \in \mathbb{I} \times U : u \in
\overline{\mathscr{K}_{t^\ast}(U \cap \bar B_R(0))}\}$ is compact-fibred, bounded, positively
invariant, and (when $\mathbb{I}$ is unbounded above) forward absorbing with absorption time
$S = 2$. -/
theorem prop_urysohn_ide_dissipativity {Ω : Type*} [PseudoMetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {d : ℕ} {μ : Measure Ω}
    {I : Set ℤ} (hI : IsDiscreteInterval I) {Z : Set (EucSpace d)} (hZ : IsClosed Z)
    {k : ℤ → Ω → Ω → EucSpace d → EucSpace d} {κ : ℤ → Ω → Ω → ℝ}
    (hk2 : ∀ t ∈ I, HypH2 μ (k t) Z) (hk3 : ∀ t ∈ I, HypH3 μ (k t) Z (κ t))
    (hbdd_ρ : BddAbove (Set.range fun t : I ↦ urysohnBound μ (κ t.1)))
    (hMaps : ∀ t ∈ I, MapsTo (urysohnOp μ (k t) Z) (ideStateSet Ω Z) (ideStateSet Ω Z)) :
    let U := ideStateSet Ω Z
    let F := fun t ↦ urysohnOp μ (k t) Z
    let R := ⨆ t : I, urysohnBound μ (κ t.1)
    let 𝒜 := {p ∈ I ×ˢ U |
      p.2 ∈ closure (F (ideStepIndex I p.1) '' (U ∩ Metric.closedBall 0 R))}
    IsFibreCompact I 𝒜 ∧ IsBoundedNonaut I 𝒜 ∧ IsPosInvariant I F 𝒜 ∧
      (IsUnboundedAbove I →
        (∀ τ ∈ I, ∀ ℬ ⊆ I ×ˢ U, IsBoundedNonaut I ℬ → ∀ s : ℕ, 2 ≤ s →
          genSol F (τ + s) τ '' nonautFibre ℬ τ ⊆ nonautFibre 𝒜 (τ + s)) ∧
        IsForwardAbsorbing I U F 𝒜) := by
  intro U F R 𝒜
  have hR_ge : ∀ t ∈ I, urysohnBound μ (κ t) ≤ R := fun t ht ↦ le_ciSup hbdd_ρ ⟨t, ht⟩
  have hsub_cl : ∀ t ∈ I, closure (F (ideStepIndex I t) '' (U ∩ Metric.closedBall 0 R)) ⊆
      U ∩ Metric.closedBall 0 R := fun t ht ↦ by
    have hidx := ideStepIndex_mem hI ht
    refine ((isClosed_ideStateSet hZ).inter Metric.isClosed_closedBall).closure_subset_iff.mpr ?_
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨hMaps _ hidx hv.1, mem_closedBall_zero_iff.mpr
      ((norm_urysohnOp_le (hk2 _ hidx) (hk3 _ hidx) hv.1).trans (hR_ge _ hidx))⟩
  have h𝒜_comp : IsFibreCompact I 𝒜 := isFibreCompact_iff.mpr fun t ht ↦ by
    have hfib : nonautFibre 𝒜 t =
        closure (F (ideStepIndex I t) '' (U ∩ Metric.closedBall 0 R)) := by
      ext u; rw [mem_nonautFibre_iff]
      exact ⟨fun hu ↦ hu.2, fun hu ↦ ⟨⟨ht, (hsub_cl t ht hu).1⟩, hu⟩⟩
    rw [hfib]; have hidx := ideStepIndex_mem hI ht
    have hcc := isCompletelyContinuousOn_urysohnOp (hk2 _ hidx) (hk3 _ hidx)
    rw [isCompletelyContinuousOn_iff, hasDarboWith_iff, mapsBoundedOn_iff] at hcc
    have hbdd_sub : IsBounded (U ∩ Metric.closedBall (0 : C(Ω, EucSpace d)) R) :=
      Metric.isBounded_closedBall.subset inter_subset_right
    have h0 := hcc.2.2.2 _ inter_subset_left hbdd_sub; rw [zero_mul] at h0
    exact (Metric.kuratowskiMeasure_eq_zero_iff_isCompact_closure_of_isBounded
      (hcc.2.1 _ inter_subset_left hbdd_sub)).mp
      (le_antisymm h0 (Metric.kuratowskiMeasure_nonneg _))
  have h𝒜_bdd : IsBoundedNonaut I 𝒜 := isBoundedNonaut_iff.mpr
    ⟨max 1 (R + 1), 0, by positivity, fun t ht u hu ↦ by
      rw [mem_nonautFibre_iff] at hu; rw [Metric.mem_ball, dist_zero_right]
      exact (mem_closedBall_zero_iff.mp (hsub_cl t ht hu.2).2).trans_lt
        (by linarith [le_max_right 1 (R + 1)])⟩
  have h𝒜_pos : IsPosInvariant I F 𝒜 := isPosInvariant_iff.mpr fun t ht ↦ by
    rintro _ ⟨u, hu, rfl⟩; have ht' := mem_stepSet_iff.mp ht
    have hu_sub := hsub_cl t ht'.1 (mem_nonautFibre_iff.mp hu).2
    refine mem_nonautFibre_iff.mpr ⟨⟨ht'.2, hMaps t ht'.1 hu_sub.1⟩, ?_⟩
    rw [ideStepIndex_succ ht'.1]; exact subset_closure ⟨u, hu_sub, rfl⟩
  refine ⟨h𝒜_comp, h𝒜_bdd, h𝒜_pos, fun htop ↦ ?_⟩
  have hMaps_step : ∀ t ∈ stepSet I, MapsTo (F t) U U := fun t ht ↦
    hMaps t (mem_stepSet_iff.mp ht).1
  have hfwd : ∀ τ ∈ I, ∀ ℬ ⊆ I ×ˢ U, IsBoundedNonaut I ℬ → ∀ s : ℕ, 2 ≤ s →
      genSol F (τ + s) τ '' nonautFibre ℬ τ ⊆ nonautFibre 𝒜 (τ + s) := by
    rintro τ hτ ℬ hℬ _ s hs _ ⟨u, hu, rfl⟩; rw [mem_nonautFibre_iff] at hu ⊢
    have hts := hI.add_nat_mem htop hτ s
    have ht1 := hI.add_nat_mem htop hτ (s - 1)
    have ht2 := hI.add_nat_mem htop hτ (s - 2)
    have hsol2 := genSol_mem hI hMaps_step hτ ht2 (by omega) (hℬ hu).2
    have hsucc2 : (τ + ((s - 2 : ℕ) : ℤ)) + 1 = τ + ((s - 1 : ℕ) : ℤ) := by omega
    have hsol1_U := genSol_mem hI hMaps_step hτ ht1 (by omega) (hℬ hu).2
    have hsol1_R : ‖genSol F (τ + ((s - 1 : ℕ) : ℤ)) τ u‖ ≤ R := by
      rw [← hsucc2, genSol_succ_of_le F (by omega)]
      exact (norm_urysohnOp_le (hk2 _ ht2) (hk3 _ ht2) hsol2).trans (hR_ge _ ht2)
    have hsucc1 : (τ + ((s - 1 : ℕ) : ℤ)) + 1 = τ + (s : ℤ) := by omega
    rw [← hsucc1, genSol_succ_of_le F (by omega)]
    refine ⟨⟨hsucc1.symm ▸ hts, hMaps _ ht1 hsol1_U⟩, ?_⟩
    dsimp only; rw [ideStepIndex_succ ht1]
    exact subset_closure ⟨_, ⟨hsol1_U, mem_closedBall_zero_iff.mpr hsol1_R⟩, rfl⟩
  exact ⟨hfwd, isForwardAbsorbing_iff.mpr
    ⟨fun _ hp ↦ hp.1, h𝒜_bdd, fun τ hτ ℬ hℬ hℬ_bdd ↦ ⟨2, by omega, hfwd τ hτ ℬ hℬ hℬ_bdd⟩⟩⟩

end Dissipativity

end Papers.arxiv_2205_05556

end
