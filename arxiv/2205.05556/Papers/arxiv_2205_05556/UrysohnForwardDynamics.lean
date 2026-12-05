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
public import Papers.arxiv_2205_05556.ForwardLimitSets

/-!
# Forward Limit Sets and Asymptotic Invariance for Urysohn Integrodifference Equations

Forward absorbing sets, compact union targets, forward $\omega$-limit sets, and asymptotic
positive and negative invariance for pure Urysohn integrodifference equations from Section 5 of
`arXiv:2205.05556v1` under standard Lean axioms. Genuine-carrier Urysohn IDE counterexamples on
$[0, 1]$ live in `Papers.arxiv_2205_05556.UrysohnCounterexamples`.

## Main declarations

* **Asymptotic Compactness & Limit Sets**: `urysohnAbsorbingSet`, `urysohnUnionTarget`,
  `isStronglyForwardAsymptoticallyCompactWith_urysohn`,
  `isForwardAsymptoticallyCompactWith_urysohn`, `thm55_urysohn_forwardLimitSets`.
* **Asymptotic Positive & Negative Invariance**: `thm55a_urysohn_target_posInvariant`,
  `thm55a_urysohn_forwardOmegaPlus_posInvariant`,
  `thm55a_urysohn_forwardOmegaPlus_posInvariant_of_eq`,
  `thm55b_urysohn_forwardOmegaPlus_negInvariant`,
  `thm55b_urysohn_forwardOmegaPlus_negInvariant_of_pointwise`.

## Source correspondence

* `ForwardPullbackDynamics.tex` (Section 5, L1377–1407):
  Theorem 5.5.

## Formalization Notes

* **Theorem 5.5(a) (L1381–1383, L1393–1396)**: Forward invariance of the union target $K$ yields
  unconditional asymptotic positive invariance of $K$ (`thm55a_urysohn_target_posInvariant`),
  whereas $\omega_{\mathcal{A}}^+$ requires uniform attraction of $K$ to $\omega_{\mathcal{A}}^+$
  (`thm55a_urysohn_forwardOmegaPlus_posInvariant`); refuted without that hypothesis in
  `thm55a_ide_counterexample` (`Papers.arxiv_2205_05556.UrysohnCounterexamples`).
* **Theorem 5.5(b), display  (L1384–1386)**: Asymptotic negative invariance of
  $\omega_{\mathcal{A}}^+$ requires the finite-horizon Lipschitz product bound to be uniform over
  $\tau \in \mathbb{I}$, $t \le \tau + T$, and $x \in \Omega$
  (`thm55b_urysohn_forwardOmegaPlus_negInvariant`); refuted when $\forall \tau \in \mathbb{I}$ is
  placed outside the supremum in `thm55b_ide_counterexample`
  (`Papers.arxiv_2205_05556.UrysohnCounterexamples`).
-/

public section

namespace Papers.arxiv_2205_05556

open Set Filter Topology Bornology MeasureTheory
open scoped NNReal ENNReal

/-! ### Absorbing set, compact union target, and forward limit sets for Urysohn IDEs -/

section UrysohnDefs
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] {d : ℕ}

/-- Forward absorbing nonautonomous set $\mathcal{A} = \{(t, u) \in \mathbb{I} \times U :
u \in \overline{\mathscr{K}_{t^\ast}(U \cap \bar B_R(0))}\}$ for the Urysohn IDE. -/
noncomputable def urysohnAbsorbingSet (I : Set ℤ) (μ : Measure Ω)
    (k : ℤ → Ω → Ω → EucSpace d → EucSpace d) (Z : Set (EucSpace d))
    (κ : ℤ → Ω → Ω → ℝ) : Set (ℤ × C(Ω, EucSpace d)) :=
  let U := ideStateSet Ω Z
  let F := fun t ↦ urysohnOp μ (k t) Z
  let R := ⨆ t : I, urysohnBound μ (κ t.1)
  {p ∈ I ×ˢ U | p.2 ∈ closure (F (ideStepIndex I p.1) '' (U ∩ Metric.closedBall 0 R))}

lemma urysohnAbsorbingSet_def (I : Set ℤ) (μ : Measure Ω)
    (k : ℤ → Ω → Ω → EucSpace d → EucSpace d) (Z : Set (EucSpace d)) (κ : ℤ → Ω → Ω → ℝ) :
    urysohnAbsorbingSet I μ k Z κ =
      let U := ideStateSet Ω Z
      let F := fun t ↦ urysohnOp μ (k t) Z
      let R := ⨆ t : I, urysohnBound μ (κ t.1)
      {p ∈ I ×ˢ U |
        p.2 ∈ closure (F (ideStepIndex I p.1) '' (U ∩ Metric.closedBall 0 R))} := by rfl

/-- Closure $K := \overline{\bigcup_{t \in \mathbb{I}} \mathscr{K}_t(U \cap \bar B_R(0))}$ of the
collective image of bounded state-space balls under the Urysohn operators. -/
noncomputable def urysohnUnionTarget (I : Set ℤ) (μ : Measure Ω)
    (k : ℤ → Ω → Ω → EucSpace d → EucSpace d) (Z : Set (EucSpace d))
    (κ : ℤ → Ω → Ω → ℝ) : Set C(Ω, EucSpace d) :=
  let U := ideStateSet Ω Z
  let F := fun t ↦ urysohnOp μ (k t) Z
  let R := ⨆ t : I, urysohnBound μ (κ t.1)
  closure (⋃ t ∈ I, F t '' (U ∩ Metric.closedBall 0 R))

lemma urysohnUnionTarget_def (I : Set ℤ) (μ : Measure Ω)
    (k : ℤ → Ω → Ω → EucSpace d → EucSpace d) (Z : Set (EucSpace d)) (κ : ℤ → Ω → Ω → ℝ) :
    urysohnUnionTarget I μ k Z κ =
      let U := ideStateSet Ω Z
      let F := fun t ↦ urysohnOp μ (k t) Z
      let R := ⨆ t : I, urysohnBound μ (κ t.1)
      closure (⋃ t ∈ I, F t '' (U ∩ Metric.closedBall 0 R)) := by rfl

end UrysohnDefs

section UrysohnForwardLimitSets
variable {Ω : Type*} [PseudoMetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] {d : ℕ} {μ : Measure Ω} {I : Set ℤ} {Z : Set (EucSpace d)}
  {k : ℤ → Ω → Ω → EucSpace d → EucSpace d} {κ : ℤ → Ω → Ω → ℝ}

/-- The union target $K$ is contained in $U \cap \bar B_R(0)$. -/
lemma urysohnUnionTarget_subset_closedBall (hZ : IsClosed Z) (hk2 : ∀ t ∈ I, HypH2 μ (k t) Z)
    (hk3 : ∀ t ∈ I, HypH3 μ (k t) Z (κ t))
    (hbdd_ρ : BddAbove (Set.range fun t : I ↦ urysohnBound μ (κ t.1)))
    (hMaps : ∀ t ∈ I, MapsTo (urysohnOp μ (k t) Z) (ideStateSet Ω Z) (ideStateSet Ω Z)) :
    urysohnUnionTarget I μ k Z κ ⊆
      ideStateSet Ω Z ∩ Metric.closedBall 0 (⨆ t : I, urysohnBound μ (κ t.1)) := by
  rw [urysohnUnionTarget_def]
  refine closure_minimal (iUnion₂_subset fun t ht ↦ ?_)
    ((isClosed_ideStateSet hZ).inter Metric.isClosed_closedBall)
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨hMaps t ht hu.1, mem_closedBall_zero_iff.mpr
    ((norm_urysohnOp_le (hk2 t ht) (hk3 t ht) hu.1).trans (le_ciSup hbdd_ρ ⟨t, ht⟩))⟩

/-- The union target $K$ is contained in the state space $U$. -/
lemma urysohnUnionTarget_subset (hZ : IsClosed Z) (hk2 : ∀ t ∈ I, HypH2 μ (k t) Z)
    (hk3 : ∀ t ∈ I, HypH3 μ (k t) Z (κ t))
    (hbdd_ρ : BddAbove (Set.range fun t : I ↦ urysohnBound μ (κ t.1)))
    (hMaps : ∀ t ∈ I, MapsTo (urysohnOp μ (k t) Z) (ideStateSet Ω Z) (ideStateSet Ω Z)) :
    urysohnUnionTarget I μ k Z κ ⊆ ideStateSet Ω Z :=
  (urysohnUnionTarget_subset_closedBall hZ hk2 hk3 hbdd_ρ hMaps).trans inter_subset_left

omit [OpensMeasurableSpace Ω] in
private lemma nonautFibre_urysohnAbsorbingSet_subset_target (hI : IsDiscreteInterval I)
    {t : ℤ} (ht : t ∈ I) :
    nonautFibre (urysohnAbsorbingSet I μ k Z κ) t ⊆ urysohnUnionTarget I μ k Z κ := fun _ hu ↦ by
  rw [urysohnAbsorbingSet_def, mem_nonautFibre_iff] at hu
  rw [urysohnUnionTarget_def]
  exact closure_mono (subset_biUnion_of_mem (ideStepIndex_mem hI ht)) hu.2

private lemma genSol_urysohnUnionTarget_subset (hI : IsDiscreteInterval I)
    (htop : IsUnboundedAbove I) (hZ : IsClosed Z) (hk2 : ∀ t ∈ I, HypH2 μ (k t) Z)
    (hk3 : ∀ t ∈ I, HypH3 μ (k t) Z (κ t))
    (hbdd_ρ : BddAbove (Set.range fun t : I ↦ urysohnBound μ (κ t.1)))
    (hMaps : ∀ t ∈ I, MapsTo (urysohnOp μ (k t) Z) (ideStateSet Ω Z) (ideStateSet Ω Z))
    {τ : ℤ} (hτ : τ ∈ I) (s : ℕ) :
    genSol (fun t ↦ urysohnOp μ (k t) Z) (τ + s) τ '' urysohnUnionTarget I μ k Z κ ⊆
      urysohnUnionTarget I μ k Z κ := by
  induction s with
  | zero => simp
  | succ s ih =>
    rintro _ ⟨u, hu, rfl⟩
    have hts : τ + (s : ℤ) ∈ I := hI.add_nat_mem htop hτ s
    have hw := urysohnUnionTarget_subset_closedBall hZ hk2 hk3 hbdd_ρ hMaps (ih ⟨u, hu, rfl⟩)
    rw [show τ + ((s + 1 : ℕ) : ℤ) = (τ + s) + 1 by push_cast; ring,
      genSol_succ_of_le _ (by omega), urysohnUnionTarget_def]
    exact subset_closure (mem_biUnion hts ⟨_, hw, rfl⟩)

/-- Every fibre of `urysohnAbsorbingSet` on $\mathbb{I}$ is nonempty when $Z$ is nonempty. -/
lemma isFibreNonempty_urysohnAbsorbingSet (hI : IsDiscreteInterval I) (hZ_ne : Z.Nonempty)
    (hk2 : ∀ t ∈ I, HypH2 μ (k t) Z) (hk3 : ∀ t ∈ I, HypH3 μ (k t) Z (κ t))
    (hbdd_ρ : BddAbove (Set.range fun t : I ↦ urysohnBound μ (κ t.1)))
    (hMaps : ∀ t ∈ I, MapsTo (urysohnOp μ (k t) Z) (ideStateSet Ω Z) (ideStateSet Ω Z)) :
    IsFibreNonempty I (urysohnAbsorbingSet I μ k Z κ) := by
  obtain ⟨t₀, ht₀⟩ := (isDiscreteInterval_iff.mp hI).1
  obtain ⟨u₀, hu₀⟩ := ideStateSet_nonempty (Ω := Ω) hZ_ne
  let v₀ := urysohnOp μ (k t₀) Z u₀
  have hv₀_mem : v₀ ∈ ideStateSet Ω Z ∩ Metric.closedBall 0 (⨆ t : I, urysohnBound μ (κ t.1)) :=
    ⟨hMaps t₀ ht₀ hu₀, mem_closedBall_zero_iff.mpr
      ((norm_urysohnOp_le (hk2 t₀ ht₀) (hk3 t₀ ht₀) hu₀).trans (le_ciSup hbdd_ρ ⟨t₀, ht₀⟩))⟩
  refine isFibreNonempty_iff.mpr fun t ht ↦ ?_
  have hidx := ideStepIndex_mem hI ht
  refine ⟨urysohnOp μ (k (ideStepIndex I t)) Z v₀, ?_⟩
  rw [urysohnAbsorbingSet_def, mem_nonautFibre_iff]
  exact ⟨⟨ht, hMaps _ hidx hv₀_mem.1⟩, subset_closure ⟨v₀, hv₀_mem, rfl⟩⟩

/-- Strong $\mathcal{A}$-asymptotic compactness of the Urysohn IDE with compact union target $K$.
-/
theorem isStronglyForwardAsymptoticallyCompactWith_urysohn (hI : IsDiscreteInterval I)
    (htop : IsUnboundedAbove I) (hZ : IsClosed Z)
    (hk2 : ∀ t ∈ I, HypH2 μ (k t) Z) (hk3 : ∀ t ∈ I, HypH3 μ (k t) Z (κ t))
    (hbdd_ρ : BddAbove (Set.range fun t : I ↦ urysohnBound μ (κ t.1)))
    (hMaps : ∀ t ∈ I, MapsTo (urysohnOp μ (k t) Z) (ideStateSet Ω Z) (ideStateSet Ω Z))
    (hK_comp : IsCompact (urysohnUnionTarget I μ k Z κ)) :
    IsStronglyForwardAsymptoticallyCompactWith I (ideStateSet Ω Z)
      (fun t ↦ urysohnOp μ (k t) Z) (urysohnAbsorbingSet I μ k Z κ)
      (urysohnUnionTarget I μ k Z κ) := by
  refine isStronglyForwardAsymptoticallyCompactWith_iff.mpr
    ⟨urysohnUnionTarget_subset hZ hk2 hk3 hbdd_ρ hMaps, hK_comp, fun s τ _ hτ _ _ ↦ ?_⟩
  have hzero : ∀ n, Metric.hausdorffESemidist
      (genSol (fun t ↦ urysohnOp μ (k t) Z) (τ n + s n) (τ n) ''
        nonautFibre (urysohnAbsorbingSet I μ k Z κ) (τ n))
      (urysohnUnionTarget I μ k Z κ) = 0 := fun n ↦
    Metric.hausdorffESemidist_eq_zero_iff_subset_closure.mpr
      (((image_mono (nonautFibre_urysohnAbsorbingSet_subset_target hI (hτ n))).trans
        (genSol_urysohnUnionTarget_subset hI htop hZ hk2 hk3 hbdd_ρ hMaps (hτ n) (s n))).trans
        subset_closure)
  simp only [hzero, tendsto_const_nhds_iff]

/-- Ordinary $\mathcal{A}$-asymptotic compactness of the Urysohn IDE with compact union target
$K$. -/
theorem isForwardAsymptoticallyCompactWith_urysohn (hI : IsDiscreteInterval I)
    (htop : IsUnboundedAbove I) (hZ : IsClosed Z)
    (hk2 : ∀ t ∈ I, HypH2 μ (k t) Z) (hk3 : ∀ t ∈ I, HypH3 μ (k t) Z (κ t))
    (hbdd_ρ : BddAbove (Set.range fun t : I ↦ urysohnBound μ (κ t.1)))
    (hMaps : ∀ t ∈ I, MapsTo (urysohnOp μ (k t) Z) (ideStateSet Ω Z) (ideStateSet Ω Z))
    (hK_comp : IsCompact (urysohnUnionTarget I μ k Z κ)) :
    IsForwardAsymptoticallyCompactWith I (ideStateSet Ω Z)
      (fun t ↦ urysohnOp μ (k t) Z) (urysohnAbsorbingSet I μ k Z κ)
      (urysohnUnionTarget I μ k Z κ) := by
  have hpos : IsPosInvariant I (fun t ↦ urysohnOp μ (k t) Z)
      (urysohnAbsorbingSet I μ k Z κ) := by
    rw [urysohnAbsorbingSet_def]
    exact (prop_urysohn_ide_dissipativity hI hZ hk2 hk3 hbdd_ρ hMaps).2.2.1
  exact (isStronglyForwardAsymptoticallyCompactWith_urysohn hI htop hZ hk2 hk3 hbdd_ρ hMaps
    hK_comp).isForwardAsymptoticallyCompactWith hI htop hpos

/-- Nonemptiness, compactness, inclusion, and forward attraction of $\omega_{\mathcal{A}}^-$ and
$\omega_{\mathcal{A}}^+$ for the Urysohn IDE when $K$ is compact. -/
theorem thm55_urysohn_forwardLimitSets (hI : IsDiscreteInterval I) (htop : IsUnboundedAbove I)
    (hZ : IsClosed Z) (hZ_ne : Z.Nonempty)
    (hk2 : ∀ t ∈ I, HypH2 μ (k t) Z) (hk3 : ∀ t ∈ I, HypH3 μ (k t) Z (κ t))
    (hbdd_ρ : BddAbove (Set.range fun t : I ↦ urysohnBound μ (κ t.1)))
    (hMaps : ∀ t ∈ I, MapsTo (urysohnOp μ (k t) Z) (ideStateSet Ω Z) (ideStateSet Ω Z))
    (hK_comp : IsCompact (urysohnUnionTarget I μ k Z κ)) :
    let F := fun t ↦ urysohnOp μ (k t) Z
    let 𝒜 := urysohnAbsorbingSet I μ k Z κ
    let K := urysohnUnionTarget I μ k Z κ
    (forwardOmegaMinus I F 𝒜).Nonempty ∧ IsCompact (forwardOmegaMinus I F 𝒜) ∧
      (forwardOmegaPlus I F 𝒜).Nonempty ∧ IsCompact (forwardOmegaPlus I F 𝒜) ∧
      forwardOmegaMinus I F 𝒜 ⊆ forwardOmegaPlus I F 𝒜 ∧ forwardOmegaPlus I F 𝒜 ⊆ K ∧
      ∀ τ ∈ I, ForwardAttractsFrom F τ (nonautFibre 𝒜 τ) (forwardOmegaPlus I F 𝒜) := by
  intro F 𝒜 K
  have hdiss := prop_urysohn_ide_dissipativity hI hZ hk2 hk3 hbdd_ρ hMaps
  have hpos : IsPosInvariant I F 𝒜 := by
    dsimp only [𝒜]; rw [urysohnAbsorbingSet_def]; exact hdiss.2.2.1
  have h𝒜_ne := isFibreNonempty_urysohnAbsorbingSet hI hZ_ne hk2 hk3 hbdd_ρ hMaps
  have hK := isForwardAsymptoticallyCompactWith_urysohn hI htop hZ hk2 hk3 hbdd_ρ hMaps hK_comp
  exact ⟨forwardOmegaMinus_nonempty hI h𝒜_ne hpos hK,
    isCompact_forwardOmegaMinus hI hK,
    forwardOmegaPlus_nonempty hI h𝒜_ne hK,
    isCompact_forwardOmegaPlus hK,
    forwardOmegaMinus_subset_forwardOmegaPlus hI F 𝒜,
    forwardOmegaPlus_subset hK,
    fun τ hτ ↦ forwardAttractsFrom_forwardOmegaPlus hK hτ⟩

/-! ### Asymptotic positive and negative invariance of Urysohn IDE limit sets -/

/-- Unconditional asymptotic positive invariance of the union target $K$. -/
theorem thm55a_urysohn_target_posInvariant (hI : IsDiscreteInterval I)
    (htop : IsUnboundedAbove I) (hZ : IsClosed Z)
    (hk2 : ∀ t ∈ I, HypH2 μ (k t) Z) (hk3 : ∀ t ∈ I, HypH3 μ (k t) Z (κ t))
    (hbdd_ρ : BddAbove (Set.range fun t : I ↦ urysohnBound μ (κ t.1)))
    (hMaps : ∀ t ∈ I, MapsTo (urysohnOp μ (k t) Z) (ideStateSet Ω Z) (ideStateSet Ω Z)) :
    IsAsymptoticallyPosInvariant I (fun t ↦ urysohnOp μ (k t) Z)
      (urysohnUnionTarget I μ k Z κ) := by
  refine isAsymptoticallyPosInvariant_target_of_tendsto htop fun s τ hτ _ ↦ ?_
  have hzero : ∀ n, Metric.hausdorffESemidist
      (genSol (fun t ↦ urysohnOp μ (k t) Z) (τ n + s n) (τ n) ''
        urysohnUnionTarget I μ k Z κ) (urysohnUnionTarget I μ k Z κ) = 0 := fun n ↦
    Metric.hausdorffESemidist_eq_zero_iff_subset_closure.mpr
      ((genSol_urysohnUnionTarget_subset hI htop hZ hk2 hk3 hbdd_ρ hMaps (hτ n) (s n)).trans
        subset_closure)
  simp only [hzero, tendsto_const_nhds_iff]

/-- Asymptotic positive invariance of $\omega_{\mathcal{A}}^+$ for the Urysohn IDE under uniform
attraction of $K$ to $\omega_{\mathcal{A}}^+$. -/
theorem thm55a_urysohn_forwardOmegaPlus_posInvariant (hI : IsDiscreteInterval I)
    (htop : IsUnboundedAbove I) (hZ : IsClosed Z)
    (hk2 : ∀ t ∈ I, HypH2 μ (k t) Z) (hk3 : ∀ t ∈ I, HypH3 μ (k t) Z (κ t))
    (hbdd_ρ : BddAbove (Set.range fun t : I ↦ urysohnBound μ (κ t.1)))
    (hMaps : ∀ t ∈ I, MapsTo (urysohnOp μ (k t) Z) (ideStateSet Ω Z) (ideStateSet Ω Z))
    (hK_comp : IsCompact (urysohnUnionTarget I μ k Z κ))
    (hTend : ∀ (s : ℕ → ℕ) (τ : ℕ → ℤ), (∀ n, τ n ∈ I) → Tendsto τ atTop atTop →
      Tendsto (fun n ↦ Metric.hausdorffESemidist
        (genSol (fun t ↦ urysohnOp μ (k t) Z) (τ n + s n) (τ n) ''
          urysohnUnionTarget I μ k Z κ)
        (forwardOmegaPlus I (fun t ↦ urysohnOp μ (k t) Z)
          (urysohnAbsorbingSet I μ k Z κ))) atTop (𝓝 0)) :
    IsAsymptoticallyPosInvariant I (fun t ↦ urysohnOp μ (k t) Z)
      (forwardOmegaPlus I (fun t ↦ urysohnOp μ (k t) Z)
        (urysohnAbsorbingSet I μ k Z κ)) := by
  have hK := isForwardAsymptoticallyCompactWith_urysohn hI htop hZ hk2 hk3 hbdd_ρ hMaps hK_comp
  exact isAsymptoticallyPosInvariant_forwardOmegaPlus htop hK hTend

/-- Asymptotic positive invariance of $\omega_{\mathcal{A}}^+$ when $K = \omega_{\mathcal{A}}^+$.
-/
theorem thm55a_urysohn_forwardOmegaPlus_posInvariant_of_eq (hI : IsDiscreteInterval I)
    (htop : IsUnboundedAbove I) (hZ : IsClosed Z)
    (hk2 : ∀ t ∈ I, HypH2 μ (k t) Z) (hk3 : ∀ t ∈ I, HypH3 μ (k t) Z (κ t))
    (hbdd_ρ : BddAbove (Set.range fun t : I ↦ urysohnBound μ (κ t.1)))
    (hMaps : ∀ t ∈ I, MapsTo (urysohnOp μ (k t) Z) (ideStateSet Ω Z) (ideStateSet Ω Z))
    (hEq : urysohnUnionTarget I μ k Z κ =
      forwardOmegaPlus I (fun t ↦ urysohnOp μ (k t) Z) (urysohnAbsorbingSet I μ k Z κ)) :
    IsAsymptoticallyPosInvariant I (fun t ↦ urysohnOp μ (k t) Z)
      (forwardOmegaPlus I (fun t ↦ urysohnOp μ (k t) Z)
        (urysohnAbsorbingSet I μ k Z κ)) :=
  hEq ▸ thm55a_urysohn_target_posInvariant hI htop hZ hk2 hk3 hbdd_ρ hMaps

/-- Asymptotic negative invariance of $\omega_{\mathcal{A}}^+$ for the Urysohn IDE under local
Lipschitz bounds at radius $r \ge R$ and uniform finite-horizon Lipschitz products. -/
theorem thm55b_urysohn_forwardOmegaPlus_negInvariant (hI : IsDiscreteInterval I)
    (htop : IsUnboundedAbove I) (hZ : IsClosed Z)
    (hk2 : ∀ t ∈ I, HypH2 μ (k t) Z) (hk3 : ∀ t ∈ I, HypH3 μ (k t) Z (κ t))
    (hbdd_ρ : BddAbove (Set.range fun t : I ↦ urysohnBound μ (κ t.1)))
    (hMaps : ∀ t ∈ I, MapsTo (urysohnOp μ (k t) Z) (ideStateSet Ω Z) (ideStateSet Ω Z))
    (hK_comp : IsCompact (urysohnUnionTarget I μ k Z κ))
    {r : ℝ} (hr : (⨆ t : I, urysohnBound μ (κ t.1)) ≤ r) {lam : ℤ → Ω → Ω → ℝ}
    (hk4 : ∀ s ∈ I, HypH4At μ (k s) Z r (lam s))
    (hProd : ∀ T : ℕ, 0 < T → BddAbove {p : ℝ | ∃ τ ∈ I, ∃ t ∈ I, τ ≤ t ∧ t ≤ τ + T ∧
      p = ∏ s ∈ Finset.Ico τ t, urysohnBound μ (lam s)}) :
    IsAsymptoticallyNegInvariant I (fun t ↦ urysohnOp μ (k t) Z)
      (forwardOmegaPlus I (fun t ↦ urysohnOp μ (k t) Z)
        (urysohnAbsorbingSet I μ k Z κ)) := by
  let F := fun t ↦ urysohnOp μ (k t) Z
  let 𝒜 := urysohnAbsorbingSet I μ k Z κ
  let K := urysohnUnionTarget I μ k Z κ
  have hdiss := prop_urysohn_ide_dissipativity hI hZ hk2 hk3 hbdd_ρ hMaps
  have hpos : IsPosInvariant I F 𝒜 := by
    dsimp only [𝒜]; rw [urysohnAbsorbingSet_def]; exact hdiss.2.2.1
  have hStrong := isStronglyForwardAsymptoticallyCompactWith_urysohn hI htop hZ hk2 hk3 hbdd_ρ
    hMaps hK_comp
  have hSub_r : K ⊆ ideStateSet Ω Z ∩ Metric.closedBall 0 r :=
    (urysohnUnionTarget_subset_closedBall hZ hk2 hk3 hbdd_ρ hMaps).trans
      (inter_subset_inter_right _ (Metric.closedBall_subset_closedBall hr))
  have hIter : ∀ τ ∈ I, ∀ u₀ ∈ K, ∀ v₀ ∈ K, ∀ m : ℕ,
      ‖genSol F (τ + m) τ u₀ - genSol F (τ + m) τ v₀‖ ≤
        (∏ s ∈ Finset.Ico τ (τ + m), urysohnBound μ (lam s)) * ‖u₀ - v₀‖ := by
    intro τ hτ u₀ hu₀ v₀ hv₀ m
    induction m with
    | zero => simp
    | succ m ih =>
      have htm : τ + (m : ℤ) ∈ I := hI.add_nat_mem htop hτ m
      have hu_m := hSub_r (genSol_urysohnUnionTarget_subset hI htop hZ hk2 hk3 hbdd_ρ hMaps
        hτ m ⟨u₀, hu₀, rfl⟩)
      have hv_m := hSub_r (genSol_urysohnUnionTarget_subset hI htop hZ hk2 hk3 hbdd_ρ hMaps
        hτ m ⟨v₀, hv₀, rfl⟩)
      have hIco : Finset.Ico τ (τ + m + 1) = insert (τ + m) (Finset.Ico τ (τ + m)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [show τ + ((m + 1 : ℕ) : ℤ) = (τ + m) + 1 by push_cast; ring,
        genSol_succ_of_le F (by omega), genSol_succ_of_le F (by omega), hIco,
        Finset.prod_insert (by simp)]
      refine (norm_urysohnOp_sub_le (hk2 _ htm) (hk3 _ htm) (hk4 _ htm) hu_m hv_m).trans ?_
      have hnn := urysohnBound_nonneg (μ := μ) (hypH4At_iff.mp (hk4 _ htm)).1
      exact (mul_le_mul_of_nonneg_left ih hnn).trans_eq (by ring)
  refine isAsymptoticallyNegInvariant_forwardOmegaPlus hI htop hpos hStrong
    fun ε hε T hT ↦ ?_
  obtain ⟨M, hM⟩ := hProd T hT
  let L : ℝ := max 1 M
  have hL_pos : 0 < L := zero_lt_one.trans_le (le_max_left 1 M)
  refine ⟨ε / L, div_pos hε hL_pos, fun τ hτ u₀ hu₀ v₀ hv₀ hdist s hs ↦ ?_⟩
  have huK : u₀ ∈ K := hu₀.elim (fun h ↦ nonautFibre_urysohnAbsorbingSet_subset_target hI hτ h) id
  have hvK : v₀ ∈ K := hv₀.elim (fun h ↦ nonautFibre_urysohnAbsorbingSet_subset_target hI hτ h) id
  have hprod_le : (∏ q ∈ Finset.Ico τ (τ + s), urysohnBound μ (lam q)) ≤ L :=
    (hM ⟨τ, hτ, τ + s, hI.add_nat_mem htop hτ s, by omega, by omega, rfl⟩).trans
      (le_max_right 1 M)
  rw [dist_eq_norm] at hdist ⊢
  exact (hIter τ hτ u₀ huK v₀ hvK s).trans_lt
    (((mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left hdist hL_pos)).trans_eq (mul_div_cancel₀ ε hL_pos.ne'))

/-- Asymptotic negative invariance of $\omega_{\mathcal{A}}^+$ when $\lambda_s(x, y)$ is
independent of $x$ on a nonempty domain $\Omega$. -/
theorem thm55b_urysohn_forwardOmegaPlus_negInvariant_of_pointwise [Nonempty Ω]
    (hI : IsDiscreteInterval I) (htop : IsUnboundedAbove I) (hZ : IsClosed Z)
    (hk2 : ∀ t ∈ I, HypH2 μ (k t) Z) (hk3 : ∀ t ∈ I, HypH3 μ (k t) Z (κ t))
    (hbdd_ρ : BddAbove (Set.range fun t : I ↦ urysohnBound μ (κ t.1)))
    (hMaps : ∀ t ∈ I, MapsTo (urysohnOp μ (k t) Z) (ideStateSet Ω Z) (ideStateSet Ω Z))
    (hK_comp : IsCompact (urysohnUnionTarget I μ k Z κ))
    {r : ℝ} (hr : (⨆ t : I, urysohnBound μ (κ t.1)) ≤ r) {lam : ℤ → Ω → Ω → ℝ}
    (hk4 : ∀ s ∈ I, HypH4At μ (k s) Z r (lam s))
    (hconst_x : ∀ s ∈ I, ∀ x x₀ y : Ω, lam s x y = lam s x₀ y)
    (hProd : ∀ T : ℕ, 0 < T → BddAbove {p : ℝ | ∃ τ ∈ I, ∃ t ∈ I, τ ≤ t ∧ t ≤ τ + T ∧
      ∃ x : Ω, p = ∏ s ∈ Finset.Ico τ t, ∫ y, lam s x y ∂μ}) :
    IsAsymptoticallyNegInvariant I (fun t ↦ urysohnOp μ (k t) Z)
      (forwardOmegaPlus I (fun t ↦ urysohnOp μ (k t) Z)
        (urysohnAbsorbingSet I μ k Z κ)) := by
  refine thm55b_urysohn_forwardOmegaPlus_negInvariant hI htop hZ hk2 hk3 hbdd_ρ hMaps
    hK_comp hr hk4 fun T hT ↦ ?_
  obtain ⟨M, hM⟩ := hProd T hT; obtain ⟨x₀⟩ := ‹Nonempty Ω›
  refine ⟨M, ?_⟩
  rintro _ ⟨τ, hτ, t, ht, hle1, hle2, rfl⟩
  refine hM ⟨τ, hτ, t, ht, hle1, hle2, x₀, Finset.prod_congr rfl fun s hs ↦ ?_⟩
  have hsI := hI.mem_of_le_of_le hτ ht (Finset.mem_Ico.mp hs).1 (Finset.mem_Ico.mp hs).2.le
  have hfun : (fun x : Ω ↦ ∫ y, lam s x y ∂μ) = fun _ ↦ ∫ y, lam s x₀ y ∂μ := by
    ext x; exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ hconst_x s hsI x x₀ y)
  rw [urysohnBound_def, hfun, ciSup_const]

end UrysohnForwardLimitSets

end Papers.arxiv_2205_05556

end
