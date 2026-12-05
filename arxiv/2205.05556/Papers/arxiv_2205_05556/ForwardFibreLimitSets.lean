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

public import Papers.arxiv_2205_05556.AttractorDefs

/-!
# Forward Fibre Limit Sets and Forward $\omega$-Limit Sets (Section 4.1, Part I)

Formalization of the first half of Section 4.1 of `arXiv:2205.05556v1` under standard Lean axioms.

## Main declarations

* **Attraction Bridges & Asymptotic Compactness**: `ForwardAttractsFrom.nonempty_right`,
  `ForwardAttractsFrom.tendsto_hausdorffSemidist`,
  `forwardAttractsFrom_iff_tendsto_hausdorffSemidist`,
  `IsStronglyForwardAsymptoticallyCompactWith.isForwardAsymptoticallyCompactWith`.
* **Forward Fibre Limit Sets**: `mem_forwardFibreLimitSet_iff_seq`,
  `forwardFibreLimitSet_subset`, `forwardFibreLimitSet_nonempty`,
  `isCompact_forwardFibreLimitSet`, `forwardAttractsFrom_forwardFibreLimitSet`,
  `IsPosInvariant.forwardFibreLimitSet_mono_time`,
  `forwardFibreLimitSet_eq_iInter_closure_of_nested`, `exLem42c_counterexample`.
* **Non-Invariance Example & Forward $\omega$-Limit Sets**: `exNonInvRhs`,
  `exNonInvRhs_forwardOmegaPlus`, `exNonInvRhs_not_isPosInvariant_zero`,
  `forwardOmegaMinus_subset_forwardOmegaPlus`, `forwardOmegaPlus_subset`,
  `forwardOmegaMinus_nonempty`, `isCompact_forwardOmegaMinus`,
  `forwardOmegaPlus_nonempty`, `isCompact_forwardOmegaPlus`,
  `forwardAttractsFrom_forwardOmegaPlus`.

## Source correspondence

* `ForwardPullbackDynamics.tex` (Section 4.1, L464–618):
  Remark 4.1 (L483–493), Lemma 4.2 (, , ,
  L498–510), Remark 4.3 (, , L512–519), Corollary 4.4
  ( and , L583–590), Example 4.5 (, L592–594),
  and Theorem 4.6 (, L605–617).

## Formalization Notes

* **Corollary 4.4, display  (L586–590)**: Positive invariance of $\mathcal{A}$
  alone does not imply nestedness of $\varphi(\tau + s; \tau, \mathcal{A}(\tau))$;
  `exLem42c_valid` and `exLem42c_counterexample` refute the equality at $\tau = 0$ on
  $\mathbb{N}_0 \times [0, 1]$, while `forwardFibreLimitSet_eq_iInter_closure_of_nested` proves it
  under closure-nestedness.
-/

public section

namespace Papers.arxiv_2205_05556

open Set Filter Topology Bornology
open scoped NNReal ENNReal

/-! ### Forward attraction bridges and compact-target subsequence extraction -/

section Bridges

variable {X : Type*} [PseudoMetricSpace X]

/-- If a nonempty fibre `D` is forward attracted to `K`, then `K` must be nonempty. -/
lemma ForwardAttractsFrom.nonempty_right {F : ℤ → X → X} {τ : ℤ} {D K : Set X}
    (hD : D.Nonempty) (hAttr : ForwardAttractsFrom F τ D K) : K.Nonempty := by
  by_contra hK; rw [not_nonempty_iff_eq_empty] at hK; subst hK
  rw [forwardAttractsFrom_iff] at hAttr
  have htop : (fun s : ℕ ↦ Metric.hausdorffESemidist (genSol F (τ + s) τ '' D) ∅) =
      fun _ ↦ (⊤ : ℝ≥0∞) := by ext s; exact Metric.hausdorffESemidist_empty_right (hD.image _)
  rw [htop, tendsto_const_nhds_iff] at hAttr
  exact ENNReal.top_ne_zero hAttr

/-- Extended `ForwardAttractsFrom` implies convergence of real `Metric.hausdorffSemidist` to `0`.
-/
lemma ForwardAttractsFrom.tendsto_hausdorffSemidist {F : ℤ → X → X} {τ : ℤ} {D K : Set X}
    (hAttr : ForwardAttractsFrom F τ D K) :
    Tendsto (fun s : ℕ ↦ Metric.hausdorffSemidist (genSol F (τ + s) τ '' D) K)
      atTop (𝓝 0) := by
  rw [forwardAttractsFrom_iff] at hAttr; simp only [Metric.hausdorffSemidist_def]
  exact ENNReal.toReal_zero ▸ (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hAttr

/-- Under eventual boundedness and `K.Nonempty`, `ForwardAttractsFrom` is equivalent to
convergence of `Metric.hausdorffSemidist` to `0`. -/
lemma forwardAttractsFrom_iff_tendsto_hausdorffSemidist {F : ℤ → X → X} {τ : ℤ} {D K : Set X}
    (hBdd : ∀ᶠ s : ℕ in atTop, IsBounded (genSol F (τ + s) τ '' D)) (hK : K.Nonempty) :
    ForwardAttractsFrom F τ D K ↔
      Tendsto (fun s : ℕ ↦ Metric.hausdorffSemidist (genSol F (τ + s) τ '' D) K)
        atTop (𝓝 0) := by
  refine ⟨fun h ↦ h.tendsto_hausdorffSemidist, fun h ↦ ?_⟩
  rw [forwardAttractsFrom_iff]
  have hOf : Tendsto (fun s : ℕ ↦
      ENNReal.ofReal (Metric.hausdorffSemidist (genSol F (τ + s) τ '' D) K)) atTop (𝓝 0) :=
    ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp h
  refine hOf.congr' ?_
  filter_upwards [hBdd] with s hs; exact Metric.ofReal_hausdorffSemidist hs hK

/-- If `K` is compact and forward attracts `D`, then `genSol F (τ + s) τ '' D` is eventually
bounded. -/
lemma ForwardAttractsFrom.eventually_isBounded {F : ℤ → X → X} {τ : ℤ} {D K : Set X}
    (hKc : IsCompact K) (hAttr : ForwardAttractsFrom F τ D K) :
    ∀ᶠ s : ℕ in atTop, IsBounded (genSol F (τ + s) τ '' D) := by
  rcases D.eq_empty_or_nonempty with rfl | hD
  · exact Eventually.of_forall fun _ ↦ by simp
  have hKne : K.Nonempty := hAttr.nonempty_right hD
  rcases hKc.isBounded.subset_ball hKne.some with ⟨R, hR⟩
  rw [forwardAttractsFrom_iff, ENNReal.tendsto_atTop_zero] at hAttr
  obtain ⟨N, hN⟩ := hAttr (1 / 2 : ℝ≥0∞) (by norm_num)
  refine eventually_atTop.mpr ⟨N, fun s hs ↦
    (Metric.isBounded_ball (x := hKne.some) (r := R + 1)).subset fun x hx ↦ ?_⟩
  have hlt : Metric.hausdorffESemidist (genSol F (τ + s) τ '' D) K < 1 :=
    (hN s hs).trans_lt (by norm_num)
  obtain ⟨y, hyK, hxy⟩ := Metric.exists_edist_lt_of_hausdorffESemidist_lt hx hlt
  have hxy' : dist x y < 1 := by
    rwa [edist_dist, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hxy
  exact Metric.mem_ball.mpr
    (by linarith [dist_triangle x y hKne.some, Metric.mem_ball.mp (hR hyK)])

/-- Extract a convergent subsequence into compact `K` when `hausdorffESemidist (S n) K → 0` and
`y n ∈ S n`. -/
lemma tendsto_subseq_of_hausdorffESemidist {K : Set X} (hKc : IsCompact K)
    {S : ℕ → Set X} {y : ℕ → X} (hy : ∀ n, y n ∈ S n)
    (hDist : Tendsto (fun n ↦ Metric.hausdorffESemidist (S n) K) atTop (𝓝 0)) :
    ∃ kbar ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (y ∘ φ) atTop (𝓝 kbar) := by
  have hKne : K.Nonempty := by
    by_contra hK; rw [not_nonempty_iff_eq_empty] at hK; subst hK
    have htop : (fun n ↦ Metric.hausdorffESemidist (S n) ∅) = fun _ ↦ (⊤ : ℝ≥0∞) := by
      ext n; exact Metric.hausdorffESemidist_empty_right ⟨y n, hy n⟩
    rw [htop, tendsto_const_nhds_iff] at hDist; exact ENNReal.top_ne_zero hDist
  have hchoice : ∀ n : ℕ, ∃ k ∈ K,
      edist (y n) k < Metric.infEDist (y n) K + ENNReal.ofReal ((n : ℝ) + 1)⁻¹ := fun n ↦
    Metric.infEDist_lt_iff.mp (ENNReal.lt_add_right (Metric.infEDist_ne_top hKne)
      (ENNReal.ofReal_pos.mpr (by positivity)).ne')
  choose k hkK hkDist using hchoice
  obtain ⟨kbar, hkbar, φ, hφMono, hφLim⟩ := hKc.tendsto_subseq hkK
  refine ⟨kbar, hkbar, φ, hφMono, ?_⟩
  have hinv : Tendsto (fun j : ℕ ↦ ENNReal.ofReal ((φ j : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp
      (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφMono.tendsto_atTop).congr
        fun j ↦ by simp [one_div])
  have hed : Tendsto (fun j ↦ edist (y (φ j)) (k (φ j))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (hDist.comp hφMono.tendsto_atTop).add hinv) (fun _ ↦ bot_le)
      (fun j ↦ (hkDist (φ j)).le.trans
        (add_le_add (Metric.infEDist_le_hausdorffESemidist (hy (φ j))) le_rfl))
  have hdist0 : Tendsto (fun j ↦ dist (y (φ j)) (k (φ j))) atTop (𝓝 0) :=
    ENNReal.toReal_zero ▸ ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hed).congr
      fun j ↦ (dist_edist _ _).symm
  exact tendsto_iff_dist_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (by simpa using hdist0.add (tendsto_iff_dist_tendsto_zero.mp hφLim))
    (fun _ ↦ dist_nonneg) (fun j ↦ dist_triangle (y (φ j)) (k (φ j)) kbar))

end Bridges

/-! ### Remark 4.1: Strong vs. ordinary $\mathcal{A}$-asymptotic compactness -/

section Remark41

variable {X : Type*} [PseudoMetricSpace X]

/-- Under positive invariance of `𝒜` on a discrete interval `I` unbounded above, strong
`𝒜`-asymptotic compactness with compact `K ⊆ U` implies `𝒜`-asymptotic compactness with `K`. -/
theorem IsStronglyForwardAsymptoticallyCompactWith.isForwardAsymptoticallyCompactWith
    {I : Set ℤ} {U : Set X} {F : ℤ → X → X} {𝒜 : Set (ℤ × X)} {K : Set X}
    (hI : IsDiscreteInterval I) (htop : IsUnboundedAbove I) (hpos : IsPosInvariant I F 𝒜)
    (hK : IsStronglyForwardAsymptoticallyCompactWith I U F 𝒜 K) :
    IsForwardAsymptoticallyCompactWith I U F 𝒜 K := by
  rcases isStronglyForwardAsymptoticallyCompactWith_iff.mp hK with ⟨hKU, hKc, hStrong⟩
  refine isForwardAsymptoticallyCompactWith_iff.mpr ⟨hKU, hKc, fun τ hτ ↦ ?_⟩
  rw [forwardAttractsFrom_iff]
  by_contra hNot; rw [ENNReal.tendsto_atTop_zero] at hNot; push Not at hNot
  rcases hNot with ⟨ε, hε, hBad⟩
  choose s hs_ge hs_lt using fun n : ℕ ↦ hBad (n + 2)
  let m : ℕ → ℕ := fun n ↦ s n / 2
  let r : ℕ → ℕ := fun n ↦ s n - m n
  let τSeq : ℕ → ℤ := fun n ↦ τ + (m n : ℤ)
  have hm_tend : Tendsto m atTop atTop := tendsto_atTop_atTop.mpr fun N ↦ ⟨2 * N, fun n hn ↦ by
    have := hs_ge n; dsimp [m]; omega⟩
  have hr_tend : Tendsto r atTop atTop := tendsto_atTop_atTop.mpr fun N ↦ ⟨2 * N, fun n hn ↦ by
    have := hs_ge n; dsimp [r, m]; omega⟩
  have hτSeq_mem : ∀ n, τSeq n ∈ I := fun n ↦ hI.add_nat_mem htop hτ (m n)
  have hτSeq_tend : Tendsto τSeq atTop atTop := tendsto_atTop_atTop.mpr fun M ↦ by
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp (tendsto_natCast_atTop_atTop.comp hm_tend) (M - τ)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 := hN n hn; dsimp only [Function.comp_def, τSeq] at h1 ⊢; omega
  have hLim := hStrong r τSeq (fun n ↦ by have := hs_ge n; dsimp [r, m]; omega)
    hτSeq_mem hr_tend hτSeq_tend
  have hLe : ∀ n, ε ≤ Metric.hausdorffESemidist
      (genSol F (τSeq n + r n) (τSeq n) '' nonautFibre 𝒜 (τSeq n)) K := fun n ↦ by
    have hτ_le : τ ≤ τSeq n := by dsimp [τSeq]; omega
    have hr_le : τSeq n ≤ τSeq n + (r n : ℤ) := by omega
    have hEq : τ + (s n : ℤ) = τSeq n + (r n : ℤ) := by dsimp [τSeq, r, m]; omega
    have himg : genSol F (τ + s n) τ '' nonautFibre 𝒜 τ ⊆
        genSol F (τSeq n + r n) (τSeq n) '' nonautFibre 𝒜 (τSeq n) := by
      rintro _ ⟨u, hu, rfl⟩; rw [hEq, ← genSol_process F hτ_le hr_le u]
      exact ⟨_, hpos.image_genSol_subset hI hτ (hτSeq_mem n) hτ_le ⟨u, hu, rfl⟩, rfl⟩
    exact (hs_lt n).le.trans (Metric.hausdorffESemidist_mono_left himg)
  exact hε.ne' (tendsto_nhds_unique tendsto_const_nhds
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim (fun _ ↦ bot_le) hLe))

/-- Under positive invariance of `𝒜` on a discrete interval `I` unbounded above, strong
`𝒜`-asymptotic compactness implies `𝒜`-asymptotic compactness. -/
theorem IsStronglyForwardAsymptoticallyCompact.isForwardAsymptoticallyCompact
    {I : Set ℤ} {U : Set X} {F : ℤ → X → X} {𝒜 : Set (ℤ × X)}
    (hI : IsDiscreteInterval I) (htop : IsUnboundedAbove I) (hpos : IsPosInvariant I F 𝒜)
    (hStrong : IsStronglyForwardAsymptoticallyCompact I U F 𝒜) :
    IsForwardAsymptoticallyCompact I U F 𝒜 := by
  rcases isStronglyForwardAsymptoticallyCompact_iff.mp hStrong with ⟨K, hK⟩
  exact isForwardAsymptoticallyCompact_iff.mpr
    ⟨K, hK.isForwardAsymptoticallyCompactWith hI htop hpos⟩

end Remark41

/-! ### Remark 4.3 and Lemma 4.2: Forward fibre limit sets $\Omega_{\mathcal{A}}(\tau)$ -/

section FibreLimitSets

/-- Every forward fibre limit set $\Omega_{\mathcal{A}}(\tau)$ is closed. -/
lemma isClosed_forwardFibreLimitSet {X : Type*} [TopologicalSpace X]
    (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) (τ : ℤ) :
    IsClosed (forwardFibreLimitSet F 𝒜 τ) := by
  rw [forwardFibreLimitSet_def]; exact isClosed_iInter fun _ ↦ isClosed_closure

/-- Inclusion $\mathcal{A}_1 \subseteq \mathcal{A}_2$ implies
$\Omega_{\mathcal{A}_1}(\tau) \subseteq \Omega_{\mathcal{A}_2}(\tau)$. -/
theorem forwardFibreLimitSet_mono {X : Type*} [TopologicalSpace X] {F : ℤ → X → X}
    {𝒜₁ 𝒜₂ : Set (ℤ × X)} (hsub : 𝒜₁ ⊆ 𝒜₂) (τ : ℤ) :
    forwardFibreLimitSet F 𝒜₁ τ ⊆ forwardFibreLimitSet F 𝒜₂ τ := by
  rw [forwardFibreLimitSet_def, forwardFibreLimitSet_def]
  exact iInter_mono fun _ ↦ closure_mono (iUnion₂_mono fun _ _ ↦
    image_mono (nonautFibre_mono hsub τ))

/-- Sequential characterization of membership in $\Omega_{\mathcal{A}}(\tau)$. -/
theorem mem_forwardFibreLimitSet_iff_seq {X : Type*} [PseudoMetricSpace X]
    {F : ℤ → X → X} {𝒜 : Set (ℤ × X)} {τ : ℤ} {v : X} :
    v ∈ forwardFibreLimitSet F 𝒜 τ ↔
      ∃ (s : ℕ → ℕ) (a : ℕ → X), Tendsto s atTop atTop ∧ (∀ n, a n ∈ nonautFibre 𝒜 τ) ∧
        Tendsto (fun n ↦ genSol F (τ + s n) τ (a n)) atTop (𝓝 v) := by
  rw [forwardFibreLimitSet_def]; constructor
  · intro hv; rw [mem_iInter] at hv
    have hpt : ∀ n : ℕ, ∃ s : ℕ, ∃ a ∈ nonautFibre 𝒜 τ,
        n ≤ s ∧ dist (genSol F (τ + s) τ a) v < 1 / ((n : ℝ) + 1) := fun n ↦ by
      obtain ⟨y, hy, hyd⟩ := Metric.mem_closure_iff.mp (hv n) (1 / ((n : ℝ) + 1)) (by positivity)
      rw [mem_iUnion₂] at hy; rcases hy with ⟨s, hs_ge, a, ha, rfl⟩
      exact ⟨s, a, ha, hs_ge, by simpa [dist_comm] using hyd⟩
    choose s a ha hs_ge hdist using hpt
    exact ⟨s, a, tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ hn.trans (hs_ge n)⟩, ha,
      tendsto_iff_dist_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ dist_nonneg)
        (fun n ↦ (hdist n).le))⟩
  · rintro ⟨s, a, hs, ha, hlim⟩
    refine mem_iInter.mpr fun m ↦ mem_closure_of_tendsto hlim ?_
    filter_upwards [eventually_atTop.mpr (tendsto_atTop_atTop.mp hs m)] with n hn
    exact mem_iUnion₂.mpr ⟨s n, hn, a n, ha n, rfl⟩

section Lemma42

variable {X : Type*} [MetricSpace X]

/-- Under $\mathcal{A}$-asymptotic compactness with $K$, $\Omega_{\mathcal{A}}(\tau) \subseteq K$
for every $\tau \in I$. -/
theorem forwardFibreLimitSet_subset {I : Set ℤ} {U : Set X} {F : ℤ → X → X}
    {𝒜 : Set (ℤ × X)} {K : Set X} (hK : IsForwardAsymptoticallyCompactWith I U F 𝒜 K)
    {τ : ℤ} (hτ : τ ∈ I) :
    forwardFibreLimitSet F 𝒜 τ ⊆ K := by
  intro v hv
  rcases isForwardAsymptoticallyCompactWith_iff.mp hK with ⟨_, hKc, hAttr⟩
  obtain ⟨s, a, hs, ha, hlim⟩ := mem_forwardFibreLimitSet_iff_seq.mp hv
  rw [← hKc.isClosed.closure_eq, Metric.mem_closure_iff]; intro ε hε
  have hDist : Tendsto (fun n ↦
      Metric.hausdorffESemidist (genSol F (τ + s n) τ '' nonautFibre 𝒜 τ) K) atTop (𝓝 0) :=
    (forwardAttractsFrom_iff.mp (hAttr τ hτ)).comp hs
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := ENNReal.tendsto_atTop_zero.mp hDist
    (ENNReal.ofReal (ε / 3)) (ENNReal.ofReal_pos.mpr (by linarith))
  let N := max N₁ N₂
  have hlt : Metric.hausdorffESemidist (genSol F (τ + s N) τ '' nonautFibre 𝒜 τ) K <
      ENNReal.ofReal (ε / 2) :=
    (hN₂ N (le_max_right _ _)).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  obtain ⟨k, hkK, hdk⟩ := Metric.exists_dist_lt_of_hausdorffESemidist_lt hlt ⟨a N, ha N, rfl⟩
  have htri := dist_triangle v (genSol F (τ + s N) τ (a N)) k
  have h1 := hN₁ N (le_max_left _ _); rw [dist_comm] at h1
  exact ⟨k, hkK, by linarith⟩

/-- For fibrewise nonempty $\mathcal{A}$ forward asymptotically compact with $K$,
$\Omega_{\mathcal{A}}(\tau)$ is nonempty for every $\tau \in I$. -/
theorem forwardFibreLimitSet_nonempty {I : Set ℤ} {U : Set X} {F : ℤ → X → X}
    {𝒜 : Set (ℤ × X)} {K : Set X} (h𝒜_ne : IsFibreNonempty I 𝒜)
    (hK : IsForwardAsymptoticallyCompactWith I U F 𝒜 K) {τ : ℤ} (hτ : τ ∈ I) :
    (forwardFibreLimitSet F 𝒜 τ).Nonempty := by
  obtain ⟨a₀, ha₀⟩ := (isFibreNonempty_iff.mp h𝒜_ne) τ hτ
  rcases isForwardAsymptoticallyCompactWith_iff.mp hK with ⟨_, hKc, hAttr⟩
  obtain ⟨kbar, _, φ, hφMono, hφLim⟩ := tendsto_subseq_of_hausdorffESemidist hKc
    (S := fun n : ℕ ↦ genSol F (τ + n) τ '' nonautFibre 𝒜 τ)
    (y := fun n : ℕ ↦ genSol F (τ + n) τ a₀)
    (fun n ↦ ⟨a₀, ha₀, rfl⟩) (forwardAttractsFrom_iff.mp (hAttr τ hτ))
  exact ⟨kbar, mem_forwardFibreLimitSet_iff_seq.mpr
    ⟨φ, fun _ ↦ a₀, hφMono.tendsto_atTop, fun _ ↦ ha₀, hφLim⟩⟩

/-- Under $\mathcal{A}$-asymptotic compactness with $K$, $\Omega_{\mathcal{A}}(\tau)$ is compact
for every $\tau \in I$. -/
theorem isCompact_forwardFibreLimitSet {I : Set ℤ} {U : Set X} {F : ℤ → X → X}
    {𝒜 : Set (ℤ × X)} {K : Set X} (hK : IsForwardAsymptoticallyCompactWith I U F 𝒜 K)
    {τ : ℤ} (hτ : τ ∈ I) :
    IsCompact (forwardFibreLimitSet F 𝒜 τ) :=
  (isForwardAsymptoticallyCompactWith_iff.mp hK).2.1.of_isClosed_subset
    (isClosed_forwardFibreLimitSet F 𝒜 τ) (forwardFibreLimitSet_subset hK hτ)

/-- Under $\mathcal{A}$-asymptotic compactness with $K$, $\Omega_{\mathcal{A}}(\tau)$ forward
attracts $\mathcal{A}(\tau)$ for every $\tau \in I$. -/
theorem forwardAttractsFrom_forwardFibreLimitSet {I : Set ℤ} {U : Set X} {F : ℤ → X → X}
    {𝒜 : Set (ℤ × X)} {K : Set X} (hK : IsForwardAsymptoticallyCompactWith I U F 𝒜 K)
    {τ : ℤ} (hτ : τ ∈ I) :
    ForwardAttractsFrom F τ (nonautFibre 𝒜 τ) (forwardFibreLimitSet F 𝒜 τ) := by
  rcases isForwardAsymptoticallyCompactWith_iff.mp hK with ⟨_, hKc, hAttr⟩
  rw [forwardAttractsFrom_iff]; by_contra hNot; rw [ENNReal.tendsto_atTop_zero] at hNot
  push Not at hNot; rcases hNot with ⟨ε, hε, hBad⟩
  let δ : ℝ≥0∞ := min ε 1
  have hδpos : 0 < δ := lt_min hε zero_lt_one
  have hδne : δ ≠ ⊤ := ((min_le_right ε 1).trans_lt (by simp)).ne
  choose s hs_ge hs_lt using hBad
  have hS_tend : Tendsto s atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ hn.trans (hs_ge n)⟩
  have hpt : ∀ n : ℕ, ∃ a ∈ nonautFibre 𝒜 τ,
      δ / 2 < Metric.infEDist (genSol F (τ + s n) τ a) (forwardFibreLimitSet F 𝒜 τ) := fun n ↦ by
    have hhalf : δ / 2 < Metric.hausdorffESemidist
        (genSol F (τ + s n) τ '' nonautFibre 𝒜 τ) (forwardFibreLimitSet F 𝒜 τ) :=
      (ENNReal.half_lt_self hδpos.ne' hδne).trans_le ((min_le_left ε 1).trans (hs_lt n).le)
    obtain ⟨_, ⟨a, ha, rfl⟩, hinf⟩ := Metric.lt_hausdorffESemidist_iff.mp hhalf
    exact ⟨a, ha, hinf⟩
  choose a ha hinf using hpt
  obtain ⟨kbar, _, φ, hφMono, hφLim⟩ := tendsto_subseq_of_hausdorffESemidist hKc
    (S := fun n ↦ genSol F (τ + s n) τ '' nonautFibre 𝒜 τ)
    (y := fun n ↦ genSol F (τ + s n) τ (a n))
    (fun n ↦ ⟨a n, ha n, rfl⟩) ((forwardAttractsFrom_iff.mp (hAttr τ hτ)).comp hS_tend)
  have hkbar_mem : kbar ∈ forwardFibreLimitSet F 𝒜 τ :=
    mem_forwardFibreLimitSet_iff_seq.mpr
      ⟨s ∘ φ, a ∘ φ, hS_tend.comp hφMono.tendsto_atTop, fun j ↦ ha (φ j), hφLim⟩
  have hlim_edist : Tendsto (fun j ↦ edist (genSol F (τ + s (φ j)) τ (a (φ j))) kbar)
      atTop (𝓝 0) :=
    ENNReal.ofReal_zero ▸ ((ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_iff_dist_tendsto_zero.mp hφLim)).congr fun j ↦ (edist_dist _ _).symm
  obtain ⟨J, hJ⟩ :=
    (ENNReal.tendsto_atTop_zero.mp hlim_edist) (δ / 2) (ENNReal.half_pos hδpos.ne')
  exact (hinf (φ J)).not_ge ((Metric.infEDist_le_edist_of_mem hkbar_mem).trans (hJ J le_rfl))

/-- Under $\mathcal{A}$-asymptotic compactness with $K$, `Metric.hausdorffSemidist` from
$\varphi(\tau + s; \tau, \mathcal{A}(\tau))$ to $\Omega_{\mathcal{A}}(\tau)$ tends to $0$. -/
theorem tendsto_hausdorffSemidist_forwardFibreLimitSet {I : Set ℤ} {U : Set X} {F : ℤ → X → X}
    {𝒜 : Set (ℤ × X)} {K : Set X} (hK : IsForwardAsymptoticallyCompactWith I U F 𝒜 K)
    {τ : ℤ} (hτ : τ ∈ I) :
    Tendsto (fun s : ℕ ↦
      Metric.hausdorffSemidist (genSol F (τ + s) τ '' nonautFibre 𝒜 τ)
        (forwardFibreLimitSet F 𝒜 τ)) atTop (𝓝 0) :=
  (forwardAttractsFrom_forwardFibreLimitSet hK hτ).tendsto_hausdorffSemidist

end Lemma42

end FibreLimitSets

/-! ### Corollary 4.4 and intersection-of-closures representation (`lem42c`) -/

section Corollary44

/-- Under positive invariance of $\mathcal{A}$,
$\Omega_{\mathcal{A}}(\tau) \subseteq \Omega_{\mathcal{A}}(\tau + 1)$ for
$\tau \in \mathrm{stepSet}(I)$. -/
theorem IsPosInvariant.forwardFibreLimitSet_subset_succ {X : Type*} [TopologicalSpace X]
    {I : Set ℤ} {F : ℤ → X → X} {𝒜 : Set (ℤ × X)} (hpos : IsPosInvariant I F 𝒜)
    {τ : ℤ} (hτ : τ ∈ stepSet I) :
    forwardFibreLimitSet F 𝒜 τ ⊆ forwardFibreLimitSet F 𝒜 (τ + 1) := by
  rw [forwardFibreLimitSet_def, forwardFibreLimitSet_def]; intro v hv
  rw [mem_iInter] at hv ⊢; intro s
  refine closure_mono (fun y hy ↦ ?_) (hv (s + 1))
  rw [mem_iUnion₂] at hy; rcases hy with ⟨t, ht, a, ha, rfl⟩
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, t = r + 1 := ⟨t - 1, by omega⟩
  refine mem_iUnion₂.mpr ⟨r, by omega, F τ a, (isPosInvariant_iff.mp hpos) τ hτ ⟨a, ha, rfl⟩, ?_⟩
  have hfa : F τ a = genSol F (τ + 1) τ a := by rw [genSol_succ_of_le F le_rfl, genSol_self]
  rw [show τ + ((r + 1 : ℕ) : ℤ) = (τ + 1) + (r : ℤ) by push_cast; ring, hfa,
    genSol_process F (by omega : τ ≤ τ + 1) (by omega : τ + 1 ≤ τ + 1 + r) a]

/-- Under positive invariance of $\mathcal{A}$ on a discrete interval $I$ unbounded above,
$\Omega_{\mathcal{A}}(\tau) \subseteq \Omega_{\mathcal{A}}(\tau + 1)$ for $\tau \in I$. -/
theorem IsPosInvariant.forwardFibreLimitSet_subset_succ_of_unboundedAbove {X : Type*}
    [TopologicalSpace X] {I : Set ℤ} {F : ℤ → X → X} {𝒜 : Set (ℤ × X)}
    (hI : IsDiscreteInterval I) (htop : IsUnboundedAbove I) (hpos : IsPosInvariant I F 𝒜)
    {τ : ℤ} (hτ : τ ∈ I) :
    forwardFibreLimitSet F 𝒜 τ ⊆ forwardFibreLimitSet F 𝒜 (τ + 1) :=
  hpos.forwardFibreLimitSet_subset_succ (mem_stepSet_iff.mpr ⟨hτ, hI.add_nat_mem htop hτ 1⟩)

/-- Under positive invariance of $\mathcal{A}$ on a discrete interval $I$, $\tau \le \sigma$ in
$I$ implies $\Omega_{\mathcal{A}}(\tau) \subseteq \Omega_{\mathcal{A}}(\sigma)$. -/
theorem IsPosInvariant.forwardFibreLimitSet_mono_time {X : Type*} [TopologicalSpace X]
    {I : Set ℤ} {F : ℤ → X → X} {𝒜 : Set (ℤ × X)} (hI : IsDiscreteInterval I)
    (hpos : IsPosInvariant I F 𝒜) {τ σ : ℤ} (hτ : τ ∈ I) (hσ : σ ∈ I) (hle : τ ≤ σ) :
    forwardFibreLimitSet F 𝒜 τ ⊆ forwardFibreLimitSet F 𝒜 σ := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, σ = τ + k := ⟨(σ - τ).toNat, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hkI : τ + (k : ℤ) ∈ I := hI.mem_of_le_of_le hτ hσ (by omega) (by omega)
    rw [show τ + ((k + 1 : ℕ) : ℤ) = τ + (k : ℤ) + 1 by push_cast; ring]
    exact (ih hkI (by omega)).trans
      (hpos.forwardFibreLimitSet_subset_succ (hI.mem_stepSet_of_lt hτ hσ (by omega) (by omega)))

/-- The intersection $\bigcap_{s \ge 0} \overline{\varphi(\tau + s; \tau, \mathcal{A}(\tau))}$ is
contained in $\Omega_{\mathcal{A}}(\tau)$. -/
theorem iInter_closure_genSol_subset_forwardFibreLimitSet {X : Type*} [TopologicalSpace X]
    (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) (τ : ℤ) :
    (⋂ s : ℕ, closure (genSol F (τ + s) τ '' nonautFibre 𝒜 τ)) ⊆ forwardFibreLimitSet F 𝒜 τ := by
  rw [forwardFibreLimitSet_def]
  exact iInter_mono fun s ↦ closure_mono fun x hx ↦ mem_iUnion₂.mpr ⟨s, le_rfl, hx⟩

/-- Under closure-nestedness of consecutive forward images from $\tau$,
$\Omega_{\mathcal{A}}(\tau) =
  \bigcap_{s \ge 0} \overline{\varphi(\tau + s; \tau, \mathcal{A}(\tau))}$. -/
theorem forwardFibreLimitSet_eq_iInter_closure_of_nested {X : Type*} [TopologicalSpace X]
    {F : ℤ → X → X} {𝒜 : Set (ℤ × X)} {τ : ℤ}
    (hNest : ∀ s : ℕ, genSol F (τ + (s + 1 : ℕ)) τ '' nonautFibre 𝒜 τ ⊆
      closure (genSol F (τ + s) τ '' nonautFibre 𝒜 τ)) :
    forwardFibreLimitSet F 𝒜 τ = ⋂ s : ℕ, closure (genSol F (τ + s) τ '' nonautFibre 𝒜 τ) := by
  refine Subset.antisymm ?_ (iInter_closure_genSol_subset_forwardFibreLimitSet F 𝒜 τ)
  rw [forwardFibreLimitSet_def]
  refine iInter_mono fun s ↦ closure_minimal (iUnion₂_subset fun t ht ↦ ?_) isClosed_closure
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, t = s + d := ⟨t - s, by omega⟩; clear ht
  induction d with
  | zero => exact subset_closure
  | succ d ih =>
    rw [← Nat.add_assoc]; exact (hNest (s + d)).trans (closure_minimal ih isClosed_closure)

/-- For an autonomous map $f$ leaving $\mathcal{A}(\tau)$ invariant, $\Omega_{\mathcal{A}}(\tau)$
equals $\bigcap_{s \ge 0} \overline{\varphi(\tau + s; \tau, \mathcal{A}(\tau))}$. -/
theorem forwardFibreLimitSet_autonomous_eq_iInter_closure {X : Type*} [TopologicalSpace X]
    {f : X → X} {𝒜 : Set (ℤ × X)} {τ : ℤ} (hInv : f '' nonautFibre 𝒜 τ ⊆ nonautFibre 𝒜 τ) :
    forwardFibreLimitSet (fun _ ↦ f) 𝒜 τ =
      ⋂ s : ℕ, closure (genSol (fun _ ↦ f) (τ + s) τ '' nonautFibre 𝒜 τ) := by
  refine forwardFibreLimitSet_eq_iInter_closure_of_nested fun s _ ⟨u, hu, heq⟩ ↦ ?_
  refine subset_closure ⟨f u, hInv ⟨u, hu, rfl⟩, ?_⟩
  rw [← heq, genSol_autonomous, genSol_autonomous, Function.iterate_succ_apply]

/-- Piecewise affine map $F_t(x) = 0$ for $t \le 0$ and $F_t(x) = 1 - x$ for $t > 0$. -/
noncomputable def exLem42cRhs (t : ℤ) (x : ℝ) : ℝ := if t ≤ 0 then 0 else 1 - x
lemma exLem42cRhs_def : exLem42cRhs = fun t x ↦ if t ≤ 0 then 0 else 1 - x := by rfl
@[simp]
lemma exLem42cRhs_apply (t : ℤ) (x : ℝ) : exLem42cRhs t x = if t ≤ 0 then 0 else 1 - x := by rfl

/-- On $\mathbb{N}_0 \times [0, 1]$, `exLem42cRhs` satisfies continuity, self-mapping, fibre
nonemptiness, boundedness, positive invariance, and strong forward asymptotic compactness. -/
theorem exLem42c_valid :
    let U : Set ℝ := Set.Icc (0 : ℝ) 1
    let 𝒜 : Set (ℤ × ℝ) := natZeroInterval ×ˢ U
    IsDiscreteInterval natZeroInterval ∧ IsUnboundedAbove natZeroInterval ∧ IsClosed U ∧
      (∀ t ∈ natZeroInterval, ContinuousOn (exLem42cRhs t) U ∧ MapsTo (exLem42cRhs t) U U) ∧
      IsFibreNonempty natZeroInterval 𝒜 ∧ IsBoundedNonaut natZeroInterval 𝒜 ∧
      IsPosInvariant natZeroInterval exLem42cRhs 𝒜 ∧
      IsStronglyForwardAsymptoticallyCompactWith natZeroInterval U exLem42cRhs 𝒜 U := by
  intro U 𝒜
  have hMaps : ∀ t ∈ natZeroInterval, MapsTo (exLem42cRhs t) U U := fun t _ x hx ↦ by
    rw [exLem42cRhs_apply]; split_ifs <;>
      simp only [U, mem_Icc] at hx ⊢ <;> constructor <;> linarith
  have hCont : ∀ t ∈ natZeroInterval, ContinuousOn (exLem42cRhs t) U := fun t _ ↦ by
    rw [show exLem42cRhs t = fun x ↦ if t ≤ 0 then 0 else 1 - x from by ext; rfl]
    split_ifs <;>
      [exact continuousOn_const; exact (continuous_const.sub continuous_id).continuousOn]
  have hPos : IsPosInvariant natZeroInterval exLem42cRhs 𝒜 := by
    rw [isPosInvariant_iff]; rintro t ht _ ⟨x, hx, rfl⟩
    rw [mem_stepSet_iff] at ht; rw [nonautFibre_prod ht.1] at hx; rw [nonautFibre_prod ht.2]
    exact hMaps t ht.1 hx
  refine ⟨isDiscreteInterval_natZeroInterval, isUnboundedAbove_natZeroInterval, isClosed_Icc,
    fun t ht ↦ ⟨hCont t ht, hMaps t ht⟩,
    isFibreNonempty_iff.mpr fun t ht ↦ ⟨(0 : ℝ), by rw [nonautFibre_prod ht]; norm_num [U]⟩,
    isBoundedNonaut_iff.mpr ⟨(2 : ℝ), (0 : ℝ), by norm_num, fun t ht x hx ↦ ?_⟩, hPos,
    isStronglyForwardAsymptoticallyCompactWith_iff.mpr
      ⟨Subset.rfl, isCompact_Icc, fun s τ _ hτ _ _ ↦ ?_⟩⟩
  · rw [nonautFibre_prod ht] at hx
    simp only [U, mem_Icc, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hx ⊢
    constructor <;> linarith
  · have hzero : ∀ n, Metric.hausdorffESemidist (genSol exLem42cRhs (τ n + s n) (τ n) ''
        nonautFibre 𝒜 (τ n)) U = 0 := fun n ↦ by
      have hτs := isDiscreteInterval_natZeroInterval.add_nat_mem isUnboundedAbove_natZeroInterval
        (hτ n) (s n)
      have himg := hPos.image_genSol_subset isDiscreteInterval_natZeroInterval (hτ n) hτs
        (by omega)
      rw [nonautFibre_prod hτs] at himg
      exact Metric.hausdorffESemidist_eq_zero_iff_subset_closure.mpr (himg.trans subset_closure)
    simp only [hzero, tendsto_const_nhds_iff]

/-- For `exLem42cRhs` on $\mathcal{A} = \mathbb{N}_0 \times [0, 1]$,
$\Omega_{\mathcal{A}}(0) \neq \bigcap_{s \ge 0} \overline{\varphi(s; 0, \mathcal{A}(0))}$. -/
theorem exLem42c_counterexample :
    forwardFibreLimitSet exLem42cRhs (natZeroInterval ×ˢ Set.Icc (0 : ℝ) 1) 0 ≠
      ⋂ s : ℕ, closure (genSol exLem42cRhs (0 + s) 0 ''
        nonautFibre (natZeroInterval ×ˢ Set.Icc (0 : ℝ) 1) 0) := by
  have h1 : ∀ u : ℝ, genSol exLem42cRhs (0 + (1 : ℕ)) 0 u = 0 := fun u ↦ by
    rw [show (0 : ℤ) + (1 : ℕ) = 0 + 1 by norm_num, genSol_succ_of_le _ le_rfl, genSol_self,
      exLem42cRhs_apply]; norm_num
  have hStep : ∀ k : ℕ, (∀ u : ℝ, genSol exLem42cRhs (0 + (2 * k + 1 : ℕ)) 0 u = 0) ∧
      (∀ u : ℝ, genSol exLem42cRhs (0 + (2 * k + 2 : ℕ)) 0 u = 1) := fun k ↦ by
    induction k with
    | zero =>
      refine ⟨h1, fun u ↦ ?_⟩
      rw [show (0 : ℤ) + ((2 * 0 + 2 : ℕ) : ℤ) = (0 + (1 : ℕ)) + 1 by norm_num,
        genSol_succ_of_le _ (by omega), h1 u, exLem42cRhs_apply]; norm_num
    | succ k ih =>
      have hOdd : ∀ u : ℝ, genSol exLem42cRhs (0 + (2 * (k + 1) + 1 : ℕ)) 0 u = 0 := fun u ↦ by
        rw [show (0 : ℤ) + ((2 * (k + 1) + 1 : ℕ) : ℤ) =
          (0 + ((2 * k + 2 : ℕ) : ℤ)) + 1 by push_cast; ring,
          genSol_succ_of_le _ (by omega), ih.2 u, exLem42cRhs_apply]
        split_ifs with h <;> [omega; norm_num]
      refine ⟨hOdd, fun u ↦ ?_⟩
      rw [show (0 : ℤ) + ((2 * (k + 1) + 2 : ℕ) : ℤ) =
        (0 + ((2 * (k + 1) + 1 : ℕ) : ℤ)) + 1 by push_cast; ring,
        genSol_succ_of_le _ (by omega), hOdd u, exLem42cRhs_apply]
      split_ifs with h <;> [omega; norm_num]
  have h0_mem : (0 : ℝ) ∈ forwardFibreLimitSet exLem42cRhs
      (natZeroInterval ×ˢ Set.Icc (0 : ℝ) 1) 0 := by
    refine mem_forwardFibreLimitSet_iff_seq.mpr ⟨fun k ↦ 2 * k + 1, fun _ ↦ 0,
      tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩, fun _ ↦ by simp, ?_⟩
    simp only [(fun k ↦ (hStep k).1 0)]; exact tendsto_const_nhds
  intro hEq; rw [hEq, mem_iInter] at h0_mem
  have himg2 : genSol exLem42cRhs (0 + (2 : ℕ)) 0 ''
      nonautFibre (natZeroInterval ×ˢ Set.Icc (0 : ℝ) 1) 0 ⊆ {1} := by
    rintro _ ⟨u, _, rfl⟩; exact (hStep 0).2 u
  have h01 : (0 : ℝ) ∈ ({1} : Set ℝ) := (closure_minimal himg2 isClosed_singleton) (h0_mem 2)
  norm_num at h01

end Corollary44

/-! ### Example 4.5: Forward limit sets need not be positively invariant -/

section Example45

/-- Nonautonomous affine right-hand side $F_t(u) = \alpha u + \alpha^{t_+}$ on $\mathbb{R}$. -/
noncomputable def exNonInvRhs (α : ℝ) (t : ℤ) (u : ℝ) : ℝ := α * u + α ^ t.toNat
lemma exNonInvRhs_def (α : ℝ) : exNonInvRhs α = fun t u ↦ α * u + α ^ t.toNat := by rfl
@[simp]
lemma exNonInvRhs_apply (α : ℝ) (t : ℤ) (u : ℝ) :
    exNonInvRhs α t u = α * u + α ^ t.toNat := by rfl

private lemma exNonInvRhs_genSol_succ (α : ℝ) {τ : ℤ} (hτ : 0 ≤ τ) (s : ℕ) (u : ℝ) :
    genSol (exNonInvRhs α) (τ + (s + 1 : ℕ)) τ u =
      α ^ (s + 1) * u + ((s + 1 : ℕ) : ℝ) * α ^ (τ.toNat + s) := by
  induction s with
  | zero =>
    rw [show τ + ((0 + 1 : ℕ) : ℤ) = τ + 1 by norm_num, genSol_succ_of_le _ le_rfl, genSol_self]
    simp [exNonInvRhs_apply]
  | succ s ih =>
    rw [show τ + ((s + 1 + 1 : ℕ) : ℤ) = (τ + ((s + 1 : ℕ) : ℤ)) + 1 by push_cast; ring,
      genSol_succ_of_le _ (by omega), ih, exNonInvRhs_apply,
      show (τ + ((s + 1 : ℕ) : ℤ)).toNat = τ.toNat + (s + 1) by omega]
    push_cast; ring

/-- For $\alpha \in (0, 1/2]$, $\mathcal{A} = \mathbb{N}_0 \times [-1/\alpha, 1/\alpha]$ is
positively invariant under `exNonInvRhs α`. -/
theorem exNonInvRhs_isPosInvariant {α : ℝ} (hα : α ∈ Set.Ioc 0 (1 / 2)) :
    IsPosInvariant natZeroInterval (exNonInvRhs α)
      (natZeroInterval ×ˢ Set.Icc (-(1 / α)) (1 / α)) := by
  rw [isPosInvariant_iff]; rintro t ht _ ⟨u, hu, rfl⟩
  rw [mem_stepSet_iff] at ht; rw [nonautFibre_prod ht.1] at hu
  rw [nonautFibre_prod ht.2, mem_Icc, exNonInvRhs_apply]
  have h1 : |α * u| ≤ 1 := by
    rw [abs_mul, abs_of_pos hα.1]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr hu) hα.1.le).trans_eq
      (mul_one_div_cancel hα.1.ne')
  have h2 : α ^ t.toNat ≤ 1 := pow_le_one₀ hα.1.le (by linarith [hα.2])
  have h3 : 0 ≤ α ^ t.toNat := pow_nonneg hα.1.le _
  have h4 : 2 ≤ 1 / α := by rw [le_div_iff₀ hα.1]; linarith [hα.2]
  constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2]

/-- For $\alpha \in (0, 1/2]$, $\mathcal{A} = \mathbb{N}_0 \times [-1/\alpha, 1/\alpha]$ is
bounded on $\mathbb{N}_0$. -/
theorem exNonInvRhs_isBoundedNonaut {α : ℝ} (hα : α ∈ Set.Ioc 0 (1 / 2)) :
    IsBoundedNonaut natZeroInterval (natZeroInterval ×ˢ Set.Icc (-(1 / α)) (1 / α)) := by
  have hα0 : 0 < α := hα.1
  refine isBoundedNonaut_iff.mpr ⟨1 / α + 1, 0, by positivity, fun t ht u hu ↦ ?_⟩
  rw [nonautFibre_prod ht] at hu
  simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
  constructor <;> linarith [hu.1, hu.2]

private lemma exNonInvRhs_tendsto_zero {α : ℝ} (hα : α ∈ Set.Ioc 0 (1 / 2))
    {τ : ℤ} (hτ : 0 ≤ τ) (a : ℕ → ℝ) (ha : ∀ n, a n ∈ Set.Icc (-(1 / α)) (1 / α))
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) :
    Tendsto (fun n ↦ genSol (exNonInvRhs α) (τ + s n) τ (a n)) atTop (𝓝 0) := by
  have hgeom : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hUpper : Tendsto (fun k : ℕ ↦
      (1 / α) * (1 / 2 : ℝ) ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 / α) * (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
      simpa using (hgeom.comp (tendsto_add_atTop_nat 1)).const_mul (1 / α)
    have h2 : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa [add_mul, Nat.cast_add, Nat.cast_one] using
        (tendsto_self_mul_const_pow_of_abs_lt_one (r := (1 / 2 : ℝ)) (by norm_num)).add hgeom
    simpa using h1.add h2
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hs 1
  have hS1 : Tendsto (fun n ↦ s n - 1) atTop atTop := tendsto_atTop_atTop.mpr fun M ↦ by
    obtain ⟨N₁, hN₁⟩ := tendsto_atTop_atTop.mp hs (M + 1)
    exact ⟨N₁, fun n hn ↦ by have := hN₁ n hn; omega⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hUpper.comp hS1)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, s n = m + 1 := ⟨s n - 1, by have := hN n hn; omega⟩
  dsimp only [Function.comp_def]
  rw [show s n - 1 = m by omega, hm, Nat.cast_add, Nat.cast_one, ← Nat.cast_succ,
    exNonInvRhs_genSol_succ α hτ m (a n)]
  have hpow1 : α ^ (m + 1) ≤ (1 / 2 : ℝ) ^ (m + 1) := pow_le_pow_left₀ hα.1.le hα.2 _
  have hpow2 : α ^ (τ.toNat + m) ≤ (1 / 2 : ℝ) ^ m := by
    rw [pow_add]
    exact (mul_le_of_le_one_left (pow_nonneg hα.1.le _)
      (pow_le_one₀ hα.1.le (by linarith [hα.2]))).trans (pow_le_pow_left₀ hα.1.le hα.2 _)
  simp only [sub_zero, Real.norm_eq_abs]
  have habs : |α ^ (m + 1) * a n + ((m + 1 : ℕ) : ℝ) * α ^ (τ.toNat + m)| ≤
      α ^ (m + 1) * |a n| + ((m + 1 : ℕ) : ℝ) * α ^ (τ.toNat + m) := by
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_of_nonneg (pow_nonneg hα.1.le _),
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hα.1.le _))]
  linarith [mul_le_mul hpow1 (abs_le.mpr (ha n)) (abs_nonneg _) (by positivity),
    mul_le_mul_of_nonneg_left hpow2 (Nat.cast_nonneg (m + 1))]

/-- For $\alpha \in (0, 1/2]$ and $\mathcal{A} = \mathbb{N}_0 \times [-1/\alpha, 1/\alpha]$,
$\Omega_{\mathcal{A}}(\tau) = \{0\}$ for all $\tau \in \mathbb{N}_0$. -/
theorem exNonInvRhs_forwardFibreLimitSet {α : ℝ} (hα : α ∈ Set.Ioc 0 (1 / 2))
    {τ : ℤ} (hτ : τ ∈ natZeroInterval) :
    forwardFibreLimitSet (exNonInvRhs α)
      (natZeroInterval ×ˢ Set.Icc (-(1 / α)) (1 / α)) τ = {0} := by
  have hτ0 : 0 ≤ τ := mem_natZeroInterval_iff.mp hτ
  have h0in : (0 : ℝ) ∈ Set.Icc (-(1 / α)) (1 / α) :=
    ⟨by linarith [one_div_pos.mpr hα.1], (one_div_pos.mpr hα.1).le⟩
  ext v; refine ⟨fun hv ↦ ?_, ?_⟩
  · obtain ⟨s, a, hs, ha, hlim⟩ := mem_forwardFibreLimitSet_iff_seq.mp hv
    simp only [nonautFibre_prod hτ] at ha
    exact mem_singleton_iff.mpr
      (tendsto_nhds_unique hlim (exNonInvRhs_tendsto_zero hα hτ0 a ha hs))
  · rintro rfl
    exact mem_forwardFibreLimitSet_iff_seq.mpr
      ⟨id, fun _ ↦ 0, tendsto_id, fun _ ↦ by simpa [nonautFibre_prod hτ] using h0in,
        exNonInvRhs_tendsto_zero hα hτ0 (fun _ ↦ 0) (fun _ ↦ h0in) tendsto_id⟩

/-- For $\alpha \in (0, 1/2]$ and $\mathcal{A} = \mathbb{N}_0 \times [-1/\alpha, 1/\alpha]$,
$\omega_{\mathcal{A}}^- = \{0\}$ under `exNonInvRhs α`. -/
theorem exNonInvRhs_forwardOmegaMinus {α : ℝ} (hα : α ∈ Set.Ioc 0 (1 / 2)) :
    forwardOmegaMinus natZeroInterval (exNonInvRhs α)
      (natZeroInterval ×ˢ Set.Icc (-(1 / α)) (1 / α)) = {0} := by
  rw [forwardOmegaMinus_def]; ext v; simp only [mem_iInter]
  refine ⟨fun hv ↦ ?_, fun hv τ hτ ↦ by rwa [exNonInvRhs_forwardFibreLimitSet hα hτ]⟩
  have h0 := hv 0 (by simp); rwa [exNonInvRhs_forwardFibreLimitSet hα (by simp)] at h0

/-- For $\alpha \in (0, 1/2]$ and $\mathcal{A} = \mathbb{N}_0 \times [-1/\alpha, 1/\alpha]$,
$\omega_{\mathcal{A}}^+ = \{0\}$ under `exNonInvRhs α`. -/
theorem exNonInvRhs_forwardOmegaPlus {α : ℝ} (hα : α ∈ Set.Ioc 0 (1 / 2)) :
    forwardOmegaPlus natZeroInterval (exNonInvRhs α)
      (natZeroInterval ×ˢ Set.Icc (-(1 / α)) (1 / α)) = {0} := by
  rw [forwardOmegaPlus_def]
  have hU : (⋃ τ ∈ natZeroInterval, forwardFibreLimitSet (exNonInvRhs α)
      (natZeroInterval ×ˢ Set.Icc (-(1 / α)) (1 / α)) τ) = {0} := by
    ext v; simp only [mem_iUnion, exists_prop]
    exact ⟨fun ⟨τ, hτ, hv⟩ ↦ by rwa [exNonInvRhs_forwardFibreLimitSet hα hτ] at hv,
      fun hv ↦ ⟨0, by simp, by rwa [exNonInvRhs_forwardFibreLimitSet hα (by simp)]⟩⟩
  rw [hU, closure_singleton]

/-- The constant-fibre set $\mathbb{N}_0 \times \{0\}$ is not positively invariant under
`exNonInvRhs α` since $F_0(0) = 1$. -/
theorem exNonInvRhs_not_isPosInvariant_zero (α : ℝ) :
    ¬ IsPosInvariant natZeroInterval (exNonInvRhs α) (natZeroInterval ×ˢ {0}) := by
  intro hpos
  have h1 : exNonInvRhs α 0 0 ∈ nonautFibre (natZeroInterval ×ˢ ({0} : Set ℝ)) 1 :=
    (isPosInvariant_iff.mp hpos) 0 (by simp) ⟨0, by simp, rfl⟩
  rw [nonautFibre_prod (by simp : (1 : ℤ) ∈ natZeroInterval)] at h1; simp at h1

end Example45

/-! ### Theorem 4.6: Forward $\omega$-limit sets $\omega_{\mathcal{A}}^-$ &
$\omega_{\mathcal{A}}^+$ -/

section Theorem46

/-- $\omega_{\mathcal{A}}^-$ is closed. -/
lemma isClosed_forwardOmegaMinus {X : Type*} [TopologicalSpace X]
    (I : Set ℤ) (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) : IsClosed (forwardOmegaMinus I F 𝒜) := by
  rw [forwardOmegaMinus_def]; exact isClosed_biInter fun τ _ ↦ isClosed_forwardFibreLimitSet F 𝒜 τ

/-- $\omega_{\mathcal{A}}^+$ is closed. -/
lemma isClosed_forwardOmegaPlus {X : Type*} [TopologicalSpace X]
    (I : Set ℤ) (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) : IsClosed (forwardOmegaPlus I F 𝒜) := by
  rw [forwardOmegaPlus_def]; exact isClosed_closure

/-- Every forward limit fibre $\Omega_{\mathcal{A}}(\tau)$ for $\tau \in I$ is contained in
$\omega_{\mathcal{A}}^+$. -/
lemma forwardFibreLimitSet_subset_forwardOmegaPlus {X : Type*} [TopologicalSpace X]
    {I : Set ℤ} (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) {τ : ℤ} (hτ : τ ∈ I) :
    forwardFibreLimitSet F 𝒜 τ ⊆ forwardOmegaPlus I F 𝒜 := by
  rw [forwardOmegaPlus_def]; exact (subset_biUnion_of_mem hτ).trans subset_closure

/-- On any discrete interval $I$, $\omega_{\mathcal{A}}^- \subseteq \omega_{\mathcal{A}}^+$. -/
theorem forwardOmegaMinus_subset_forwardOmegaPlus {X : Type*} [TopologicalSpace X]
    {I : Set ℤ} (hI : IsDiscreteInterval I) (F : ℤ → X → X) (𝒜 : Set (ℤ × X)) :
    forwardOmegaMinus I F 𝒜 ⊆ forwardOmegaPlus I F 𝒜 := by
  obtain ⟨τ₀, hτ₀⟩ := (isDiscreteInterval_iff.mp hI).1; rw [forwardOmegaMinus_def]
  exact (biInter_subset_of_mem hτ₀).trans (forwardFibreLimitSet_subset_forwardOmegaPlus F 𝒜 hτ₀)

section Theorem46Metric

variable {X : Type*} [MetricSpace X]

/-- Under $\mathcal{A}$-asymptotic compactness with $K$, $\omega_{\mathcal{A}}^+ \subseteq K$. -/
theorem forwardOmegaPlus_subset {I : Set ℤ} {U : Set X} {F : ℤ → X → X}
    {𝒜 : Set (ℤ × X)} {K : Set X} (hK : IsForwardAsymptoticallyCompactWith I U F 𝒜 K) :
    forwardOmegaPlus I F 𝒜 ⊆ K := by
  rw [forwardOmegaPlus_def]
  exact closure_minimal (iUnion₂_subset fun _ hτ ↦ forwardFibreLimitSet_subset hK hτ)
    (isForwardAsymptoticallyCompactWith_iff.mp hK).2.1.isClosed

/-- On a discrete interval $I$, if $\mathcal{A}$ is fibrewise nonempty and forward asymptotically
compact with $K$, then $\omega_{\mathcal{A}}^+$ is nonempty. -/
theorem forwardOmegaPlus_nonempty {I : Set ℤ} {U : Set X} {F : ℤ → X → X}
    {𝒜 : Set (ℤ × X)} {K : Set X} (hI : IsDiscreteInterval I) (h𝒜_ne : IsFibreNonempty I 𝒜)
    (hK : IsForwardAsymptoticallyCompactWith I U F 𝒜 K) : (forwardOmegaPlus I F 𝒜).Nonempty := by
  obtain ⟨τ₀, hτ₀⟩ := (isDiscreteInterval_iff.mp hI).1
  exact (forwardFibreLimitSet_nonempty h𝒜_ne hK hτ₀).mono
    (forwardFibreLimitSet_subset_forwardOmegaPlus F 𝒜 hτ₀)

/-- Under $\mathcal{A}$-asymptotic compactness with $K$, $\omega_{\mathcal{A}}^+$ is compact. -/
theorem isCompact_forwardOmegaPlus {I : Set ℤ} {U : Set X} {F : ℤ → X → X}
    {𝒜 : Set (ℤ × X)} {K : Set X} (hK : IsForwardAsymptoticallyCompactWith I U F 𝒜 K) :
    IsCompact (forwardOmegaPlus I F 𝒜) :=
  (isForwardAsymptoticallyCompactWith_iff.mp hK).2.1.of_isClosed_subset
    (isClosed_forwardOmegaPlus I F 𝒜) (forwardOmegaPlus_subset hK)

/-- On a discrete interval $I$, if $\mathcal{A}$ is fibrewise nonempty, positively invariant, and
forward asymptotically compact with $K$, then $\omega_{\mathcal{A}}^-$ is nonempty. -/
theorem forwardOmegaMinus_nonempty {I : Set ℤ} {U : Set X} {F : ℤ → X → X}
    {𝒜 : Set (ℤ × X)} {K : Set X} (hI : IsDiscreteInterval I) (h𝒜_ne : IsFibreNonempty I 𝒜)
    (hpos : IsPosInvariant I F 𝒜) (hK : IsForwardAsymptoticallyCompactWith I U F 𝒜 K) :
    (forwardOmegaMinus I F 𝒜).Nonempty := by
  have hEq : (⋂ τ ∈ I, forwardFibreLimitSet F 𝒜 τ) =
      ⋂ τ : I, forwardFibreLimitSet F 𝒜 τ.1 := by ext x; simp
  rw [forwardOmegaMinus_def, hEq]
  have : Nonempty I := (isDiscreteInterval_iff.mp hI).1.to_subtype
  refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun τ : I ↦ forwardFibreLimitSet F 𝒜 τ.1) (fun τ₁ τ₂ ↦ ?_)
    (fun τ ↦ forwardFibreLimitSet_nonempty h𝒜_ne hK τ.2)
    (fun τ ↦ isCompact_forwardFibreLimitSet hK τ.2)
    (fun τ ↦ isClosed_forwardFibreLimitSet F 𝒜 τ.1)
  have hmin_mem : min τ₁.1 τ₂.1 ∈ I := by
    rcases le_total τ₁.1 τ₂.1 with h | h <;> [rw [min_eq_left h]; rw [min_eq_right h]]
    · exact τ₁.2
    · exact τ₂.2
  exact ⟨⟨min τ₁.1 τ₂.1, hmin_mem⟩,
    hpos.forwardFibreLimitSet_mono_time hI hmin_mem τ₁.2 (min_le_left _ _),
    hpos.forwardFibreLimitSet_mono_time hI hmin_mem τ₂.2 (min_le_right _ _)⟩

/-- On a discrete interval $I$, under $\mathcal{A}$-asymptotic compactness with $K$,
$\omega_{\mathcal{A}}^-$ is compact. -/
theorem isCompact_forwardOmegaMinus {I : Set ℤ} {U : Set X} {F : ℤ → X → X}
    {𝒜 : Set (ℤ × X)} {K : Set X} (hI : IsDiscreteInterval I)
    (hK : IsForwardAsymptoticallyCompactWith I U F 𝒜 K) : IsCompact (forwardOmegaMinus I F 𝒜) :=
  (isForwardAsymptoticallyCompactWith_iff.mp hK).2.1.of_isClosed_subset
    (isClosed_forwardOmegaMinus I F 𝒜)
    ((forwardOmegaMinus_subset_forwardOmegaPlus hI F 𝒜).trans (forwardOmegaPlus_subset hK))

/-- Under $\mathcal{A}$-asymptotic compactness with $K$, $\omega_{\mathcal{A}}^+$ forward attracts
$\mathcal{A}(\tau)$ for every $\tau \in I$. -/
theorem forwardAttractsFrom_forwardOmegaPlus {I : Set ℤ} {U : Set X} {F : ℤ → X → X}
    {𝒜 : Set (ℤ × X)} {K : Set X} (hK : IsForwardAsymptoticallyCompactWith I U F 𝒜 K) {τ : ℤ}
    (hτ : τ ∈ I) : ForwardAttractsFrom F τ (nonautFibre 𝒜 τ) (forwardOmegaPlus I F 𝒜) := by
  have hAttr := forwardAttractsFrom_forwardFibreLimitSet hK hτ
  rw [forwardAttractsFrom_iff] at hAttr ⊢
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hAttr (fun _ ↦ bot_le)
    (fun _ ↦ Metric.hausdorffESemidist_anti_right
      (forwardFibreLimitSet_subset_forwardOmegaPlus F 𝒜 hτ))

/-- Under $\mathcal{A}$-asymptotic compactness with $K$, `Metric.hausdorffSemidist` from
$\varphi(\tau + s; \tau, \mathcal{A}(\tau))$ to $\omega_{\mathcal{A}}^+$ tends to $0$. -/
theorem tendsto_hausdorffSemidist_forwardOmegaPlus {I : Set ℤ} {U : Set X} {F : ℤ → X → X}
    {𝒜 : Set (ℤ × X)} {K : Set X} (hK : IsForwardAsymptoticallyCompactWith I U F 𝒜 K)
    {τ : ℤ} (hτ : τ ∈ I) :
    Tendsto (fun s : ℕ ↦ Metric.hausdorffSemidist (genSol F (τ + s) τ '' nonautFibre 𝒜 τ)
      (forwardOmegaPlus I F 𝒜)) atTop (𝓝 0) :=
  (forwardAttractsFrom_forwardOmegaPlus hK hτ).tendsto_hausdorffSemidist

end Theorem46Metric

end Theorem46

end Papers.arxiv_2205_05556

end
