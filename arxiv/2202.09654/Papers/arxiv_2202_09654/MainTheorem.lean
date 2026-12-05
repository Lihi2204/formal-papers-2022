module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nikos Tsirivas,
"Simultaneous approximation of translation operators", arXiv:2202.09654 (v1),
https://arxiv.org/abs/2202.09654v1. Original paper copyright (c) 2022 Nikos Tsirivas,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2202_09654.Definitions

import Papers.arxiv_2202_09654.DisjointDiscs

/-!
# Density of Multi-Directional Approximation Neighborhoods and Main Simultaneity Theorem

This module establishes the topological density, residuality, $G_\delta$ regularity, and
non-emptiness of the simultaneous directional translation approximation set on the Fréchet algebra
$\mathcal{H}(\mathbb{C}) =
\mathrm{TauCeti.holomorphicFunctions}\ (\top : \mathrm{Opens}\ \mathbb{C})$ of entire functions
endowed with the compact-open topology, completing the formalization of Nikos Tsirivas,
*Simultaneous approximation of translation operators* (`arXiv:2202.09654v1`):

1. **Density of countable unions of multi-directional approximation neighborhoods**:
   given an unbounded shift sequence $m : \mathbb{N} \to \mathbb{C}$, distinct angle parameters
   $\theta_1, \dots, \theta_{n_0} \in [0, 1)$, a closed-disc radius $v_0 \in \mathbb{N}$, and a
   positive reciprocal-tolerance denominator $N_0 > 0$ (matching the paper's positive-integer
   convention $\mathbb{N} = \{1, 2, \dots\}$, and generalizing $n_0 \ge 2$ to arbitrary
   $n_0 \in \mathbb{N}$), the union $\bigcup_{s \in \mathbb{N}} V_g(m_s, v_0, N_0, n_0)$ is dense
   in $\mathcal{H}(\mathbb{C})$ (`dense_iUnion_seq_multiDirApproxSet`), with positive-natural
   specialization $\bigcup_{m \ge 1} V_g(m, v_0, N_0, n_0)$ (`dense_biUnion_nat_multiDirApproxSet`).
2. **Baire category properties of the countable intersection $V$**:
   membership in the residual filter, compact-open density, $G_\delta$ regularity, and
   non-emptiness of `baireIntersectionSet p m θ` (`baireIntersectionSet_mem_residual`,
   `dense_baireIntersectionSet`, `nonempty_baireIntersectionSet`,
   `isGδ_and_dense_and_nonempty_baireIntersectionSet`).
3. **Main simultaneity theorem for $SA$**:
   unconditional $G_\delta$ regularity (`isGδ_simultaneousApproxSet`) via the equality $SA = V$
   applied to the dense Gaussian-rational polynomial enumeration `gaussianRatPolySeq`, together
   with residuality, compact-open density, and non-emptiness of `simultaneousApproxSet m θ` for
   unbounded $m$ and injective $\theta : \mathbb{N} \to [0, 1)$
   (`simultaneousApproxSet_mem_residual`, `dense_simultaneousApproxSet`,
   `nonempty_simultaneousApproxSet`, `isGδ_and_dense_and_nonempty_simultaneousApproxSet`).
4. **Operator-system solvability and individual/common universal sets $E_v$, $E$**:
   existence of an entire function $x$ and a common index sequence $(\lambda_n)$ driving
   $T_{v, m_{\lambda_n}}(x) \to g$ simultaneously for all $v \in \mathbb{N}$
   (`exists_entire_and_index_seq_tendsto_dirTranslationOp`), together with $G_\delta$ regularity
   and density of the single-angle and countable-angle individual universal sets
   (`isGδ_singleAngleUniversalSet`, `dense_singleAngleUniversalSet`,
   `isGδ_commonIndividualUniversalSet`, `isGδ_and_dense_commonIndividualUniversalSet`).
5. **Concrete intended-domain joint witness**:
   the explicit diagonal shift sequence `diagonalShiftSeq` ($s \mapsto (s + 1)(1 + i)$) and
   harmonic angle sequence `harmonicAngleSeq` ($v \mapsto 1 / (v + 2)$), instantiating all
   hypotheses simultaneously (`simultaneousApproxSet_diagonal_harmonic_nonempty_dense_gdelta`).

## Main declarations

* `Papers.arxiv_2202_09654.dense_iUnion_seq_multiDirApproxSet`,
  `Papers.arxiv_2202_09654.dense_biUnion_nat_multiDirApproxSet`:
  compact-open density of countable unions of multi-direction closed-disc approximation sets.
* `Papers.arxiv_2202_09654.baireIntersectionSet_mem_residual`,
  `Papers.arxiv_2202_09654.dense_baireIntersectionSet`,
  `Papers.arxiv_2202_09654.nonempty_baireIntersectionSet`,
  `Papers.arxiv_2202_09654.isGδ_and_dense_and_nonempty_baireIntersectionSet`:
  residuality, density, $G_\delta$ regularity, and non-emptiness of the Baire intersection $V$.
* `Papers.arxiv_2202_09654.isGδ_simultaneousApproxSet`,
  `Papers.arxiv_2202_09654.simultaneousApproxSet_mem_residual`,
  `Papers.arxiv_2202_09654.dense_simultaneousApproxSet`,
  `Papers.arxiv_2202_09654.nonempty_simultaneousApproxSet`,
  `Papers.arxiv_2202_09654.isGδ_and_dense_and_nonempty_simultaneousApproxSet`:
  $G_\delta$ regularity, residuality, density, and non-emptiness of the simultaneous
  approximation set $SA$.
* `Papers.arxiv_2202_09654.exists_entire_and_index_seq_tendsto_dirTranslationOp`,
  `Papers.arxiv_2202_09654.isGδ_singleAngleUniversalSet`,
  `Papers.arxiv_2202_09654.isGδ_commonIndividualUniversalSet`,
  `Papers.arxiv_2202_09654.dense_singleAngleUniversalSet`,
  `Papers.arxiv_2202_09654.isGδ_and_dense_commonIndividualUniversalSet`:
  solvability of the simultaneous operator-limit system and topological genericity of $E_v$ and
  $E = \bigcap_v E_v$.
* `Papers.arxiv_2202_09654.harmonicAngleSeq`,
  `Papers.arxiv_2202_09654.diagonalShiftSeq`,
  `Papers.arxiv_2202_09654.simultaneousApproxSet_diagonal_harmonic_nonempty_dense_gdelta`:
  concrete angle and unbounded-shift sequences witnessing $G_\delta$ density and non-emptiness of
  $SA$.

## Source correspondence

In Nikos Tsirivas, *Simultaneous approximation of translation operators*, `arXiv:2202.09654v1`
(`main.tex`):

* Abstract (lines 138–158): `exists_entire_and_index_seq_tendsto_dirTranslationOp`.
* Section 1 (lines 172–186): `isGδ_singleAngleUniversalSet`,
  `dense_singleAngleUniversalSet`, `isGδ_commonIndividualUniversalSet`,
  `isGδ_and_dense_commonIndividualUniversalSet`.
* Section 2, Proposition 2.1 (lines 254–402):
  `dense_biUnion_nat_multiDirApproxSet`.
* Section 2, Proposition 2.2 (lines 404–422):
  `dense_iUnion_seq_multiDirApproxSet`.
* Section 2, Proposition 2.3 (lines 446–452):
  `baireIntersectionSet_mem_residual`, `dense_baireIntersectionSet`,
  `nonempty_baireIntersectionSet`, `isGδ_and_dense_and_nonempty_baireIntersectionSet`.
* Section 2, Theorem 2.6 (lines 605–611):
  `isGδ_simultaneousApproxSet`, `simultaneousApproxSet_mem_residual`,
  `dense_simultaneousApproxSet`, `nonempty_simultaneousApproxSet`,
  `isGδ_and_dense_and_nonempty_simultaneousApproxSet`, together with the concrete instantiation
  `harmonicAngleSeq`, `diagonalShiftSeq`,
  `simultaneousApproxSet_diagonal_harmonic_nonempty_dense_gdelta`.
-/

@[expose] public section

open Filter Metric Set TopologicalSpace Topology
open TauCeti TauCeti.HolomorphicFunctions

namespace Papers.arxiv_2202_09654

/-! ### Section 1: Density of Unions of Multi-Directional Approximation Neighborhoods -/

section MultiDirDensity

private lemma dirTranslationShift_eq_mul_dirPhase (w : ℂ) (θ : ℝ) :
    dirTranslationShift w θ = w * dirPhase θ := by
  rw [dirTranslationShift_def, dirPhase_def]

private lemma exists_lt_norm_of_not_isBounded_range {m : ℕ → ℂ}
    (hm : ¬ Bornology.IsBounded (Set.range m)) (R : ℝ) :
    ∃ s : ℕ, R < ‖m s‖ := by
  by_contra h
  push Not at h
  apply hm
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
  refine ⟨R, ?_⟩
  rintro _ ⟨s, rfl⟩
  simpa only [Metric.mem_closedBall, dist_zero_right] using h s

private lemma not_isBounded_range_of_forall_exists_lt_norm {m : ℕ → ℂ}
    (h : ∀ R : ℝ, ∃ s : ℕ, R < ‖m s‖) :
    ¬ Bornology.IsBounded (Set.range m) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
  rintro ⟨R, hR⟩
  obtain ⟨s, hs⟩ := h R
  have hle : ‖m s‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hR (Set.mem_range_self s)
  linarith

/-- For any entire target `g`, closed-disc radius `v₀ : ℕ`, positive tolerance denominator
`0 < N₀`, injective family of angles `θ : Fin n₀ → ℝ` in `[0, 1)`, and complex sequence
`m : ℕ → ℂ` with unbounded range, the countable union
`⋃ s : ℕ, multiDirApproxSet g (m s) v₀ N₀ θ` is dense in
`TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`. -/
theorem dense_iUnion_seq_multiDirApproxSet (g : holomorphicFunctions (⊤ : Opens ℂ))
    {n₀ : ℕ} (v₀ : ℕ) {N₀ : ℕ} (hN₀ : 0 < N₀) {θ : Fin n₀ → ℝ}
    (hθ_mem : ∀ j, θ j ∈ Set.Ico (0 : ℝ) 1) (hθ_inj : Function.Injective θ)
    {m : ℕ → ℂ} (hm : ¬ Bornology.IsBounded (Set.range m)) :
    Dense (⋃ s : ℕ, multiDirApproxSet g (m s) v₀ N₀ θ) := by
  intro h
  have hexists : ∀ k : ℕ, ∃ f ∈ ⋃ s : ℕ, multiDirApproxSet g (m s) v₀ N₀ θ,
      ∀ z ∈ Metric.closedBall (0 : ℂ) (k : ℝ),
        ‖extend f z - extend h z‖ < (1 : ℝ) / ((k : ℝ) + 1) := by
    intro k
    let r : ℝ := max (v₀ : ℝ) (k : ℝ)
    have hr : 0 ≤ r := (Nat.cast_nonneg v₀).trans (le_max_left _ _)
    let η : ℝ := min ((1 : ℝ) / ((k : ℝ) + 1)) ((1 : ℝ) / (N₀ : ℝ))
    have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hη : 0 < η := lt_min (one_div_pos.mpr hk_pos) (one_div_pos.mpr hN₀_pos)
    obtain ⟨R, _, hR⟩ :=
      exists_threshold_forall_norm_gt_exists_polynomial_approx_translates
        hθ_mem hθ_inj hr
    obtain ⟨s, hs⟩ := exists_lt_norm_of_not_isBounded_range hm R
    obtain ⟨P, hPh, hPg⟩ := hR hs (differentiable_extend h) (differentiable_extend g) hη
    refine ⟨ofPoly P, Set.mem_iUnion.mpr ⟨s, ?_⟩, fun z hz ↦ ?_⟩
    · rw [mem_multiDirApproxSet_iff]
      intro j z hz
      have hzr : z ∈ Metric.closedBall (0 : ℂ) r :=
        Metric.closedBall_subset_closedBall (le_max_left (v₀ : ℝ) (k : ℝ)) hz
      rw [extend_ofPoly, dirTranslationShift_eq_mul_dirPhase]
      exact (hPg j z hzr).trans_le (min_le_right _ _)
    · have hzr : z ∈ Metric.closedBall (0 : ℂ) r :=
        Metric.closedBall_subset_closedBall (le_max_right (v₀ : ℝ) (k : ℝ)) hz
      rw [extend_ofPoly]
      exact (hPh z hzr).trans_le (min_le_left _ _)
  choose F hF_mem hF_approx using hexists
  have htend : Tendsto F atTop (𝓝 h) := by
    rw [tendsto_atTop_entire_iff_forall_closedBall]
    intro R₀ _hR₀ ε hε
    refine ⟨max ⌈R₀⌉₊ ⌈1 / ε⌉₊, fun k hk z hz ↦ ?_⟩
    have hR₀k : R₀ ≤ (k : ℝ) := by
      have h1 : ⌈R₀⌉₊ ≤ k := (le_max_left _ _).trans hk
      exact (Nat.le_ceil R₀).trans (by exact_mod_cast h1)
    have hzk : z ∈ Metric.closedBall (0 : ℂ) (k : ℝ) :=
      Metric.closedBall_subset_closedBall hR₀k hz
    have hεk : (1 : ℝ) / ((k : ℝ) + 1) < ε := by
      have h2 : ⌈1 / ε⌉₊ ≤ k := (le_max_right _ _).trans hk
      have hlt : 1 / ε < (k : ℝ) + 1 := by
        have hle : 1 / ε ≤ (k : ℝ) := (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast h2)
        linarith
      exact (div_lt_comm₀ hε (by positivity)).mp hlt
    exact (hF_approx k z hzk).trans hεk
  exact mem_closure_of_tendsto htend (Eventually.of_forall hF_mem)

/-- For any entire target `g`, closed-disc radius `v₀ : ℕ`, positive tolerance denominator
`0 < N₀`, and injective family of angles `θ : Fin n₀ → ℝ` in `[0, 1)`, the union
`⋃ (m : ℕ) (_ : 1 ≤ m), multiDirApproxSet g (m : ℂ) v₀ N₀ θ` over positive natural shifts is dense
in `TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`. -/
theorem dense_biUnion_nat_multiDirApproxSet (g : holomorphicFunctions (⊤ : Opens ℂ))
    {n₀ : ℕ} (v₀ : ℕ) {N₀ : ℕ} (hN₀ : 0 < N₀) {θ : Fin n₀ → ℝ}
    (hθ_mem : ∀ j, θ j ∈ Set.Ico (0 : ℝ) 1) (hθ_inj : Function.Injective θ) :
    Dense (⋃ (m : ℕ) (_ : 1 ≤ m), multiDirApproxSet g (m : ℂ) v₀ N₀ θ) := by
  have hm : ¬ Bornology.IsBounded (Set.range fun s : ℕ ↦ ((s + 1 : ℕ) : ℂ)) := by
    refine not_isBounded_range_of_forall_exists_lt_norm fun R ↦ ?_
    let s : ℕ := ⌈max R 0⌉₊
    refine ⟨s, ?_⟩
    have hR_le : R ≤ (s : ℝ) := (le_max_left R 0).trans (Nat.le_ceil (max R 0))
    rw [Complex.norm_natCast]
    push_cast
    linarith
  have hEq :
      (⋃ (m : ℕ) (_ : 1 ≤ m), multiDirApproxSet g (m : ℂ) v₀ N₀ θ) =
        ⋃ s : ℕ, multiDirApproxSet g ((s + 1 : ℕ) : ℂ) v₀ N₀ θ := by
    ext f
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨m, hm1, hf⟩
      refine ⟨m - 1, ?_⟩
      have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm1
      rwa [hm_eq]
    · rintro ⟨s, hf⟩
      exact ⟨s + 1, Nat.succ_le_succ (Nat.zero_le s), hf⟩
  rw [hEq]
  exact dense_iUnion_seq_multiDirApproxSet g v₀ hN₀ hθ_mem hθ_inj hm

end MultiDirDensity

/-! ### Section 2: Residuality, Density, and Non-Emptiness of the Baire Intersection `V` -/

section BaireIntersection

/-- For any sequence `p : ℕ → H(ℂ)`, any complex sequence `m : ℕ → ℂ` with unbounded range, and
any injective sequence of angles `θ : ℕ → ℝ` in `[0, 1)`, the countable intersection
`baireIntersectionSet p m θ` belongs to the `residual` filter of
`TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`. -/
theorem baireIntersectionSet_mem_residual (p : ℕ → holomorphicFunctions (⊤ : Opens ℂ))
    {m : ℕ → ℂ} (hm : ¬ Bornology.IsBounded (Set.range m)) {θ : ℕ → ℝ}
    (hθ_mem : ∀ n, θ n ∈ Set.Ico (0 : ℝ) 1) (hθ_inj : Function.Injective θ) :
    baireIntersectionSet p m θ ∈ residual (holomorphicFunctions (⊤ : Opens ℂ)) := by
  rw [baireIntersectionSet_def, countable_iInter_mem]
  intro v
  have : Countable (1 ≤ v) := Subsingleton.to_countable
  rw [countable_iInter_mem]
  intro _hv
  rw [countable_iInter_mem]
  intro N
  have : Countable (1 ≤ N) := Subsingleton.to_countable
  rw [countable_iInter_mem]
  intro hN
  rw [countable_iInter_mem]
  intro k
  rw [countable_iInter_mem]
  intro n
  have : Countable (2 ≤ n) := Subsingleton.to_countable
  rw [countable_iInter_mem]
  intro _hn
  exact residual_of_dense_open
    (isOpen_iUnion_seq_multiDirApproxSet (p k) v N (fun j : Fin n ↦ θ j) m)
    (dense_iUnion_seq_multiDirApproxSet (p k) v hN (fun j ↦ hθ_mem j)
      (fun _ _ hij ↦ Fin.ext (hθ_inj hij)) hm)

/-- For any sequence `p : ℕ → H(ℂ)`, any complex sequence `m : ℕ → ℂ` with unbounded range, and
any injective sequence of angles `θ : ℕ → ℝ` in `[0, 1)`, the countable intersection
`baireIntersectionSet p m θ` is dense in `TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`. -/
theorem dense_baireIntersectionSet (p : ℕ → holomorphicFunctions (⊤ : Opens ℂ))
    {m : ℕ → ℂ} (hm : ¬ Bornology.IsBounded (Set.range m)) {θ : ℕ → ℝ}
    (hθ_mem : ∀ n, θ n ∈ Set.Ico (0 : ℝ) 1) (hθ_inj : Function.Injective θ) :
    Dense (baireIntersectionSet p m θ) := by
  have := baireSpace_entire
  exact dense_of_mem_residual (baireIntersectionSet_mem_residual p hm hθ_mem hθ_inj)

/-- For any sequence `p : ℕ → H(ℂ)`, any complex sequence `m : ℕ → ℂ` with unbounded range, and
any injective sequence of angles `θ : ℕ → ℝ` in `[0, 1)`, the countable intersection
`baireIntersectionSet p m θ` is nonempty. -/
theorem nonempty_baireIntersectionSet (p : ℕ → holomorphicFunctions (⊤ : Opens ℂ))
    {m : ℕ → ℂ} (hm : ¬ Bornology.IsBounded (Set.range m)) {θ : ℕ → ℝ}
    (hθ_mem : ∀ n, θ n ∈ Set.Ico (0 : ℝ) 1) (hθ_inj : Function.Injective θ) :
    (baireIntersectionSet p m θ).Nonempty :=
  (dense_baireIntersectionSet p hm hθ_mem hθ_inj).nonempty

/-- For any sequence `p : ℕ → H(ℂ)`, any complex sequence `m : ℕ → ℂ` with unbounded range, and
any injective sequence of angles `θ : ℕ → ℝ` in `[0, 1)`, `baireIntersectionSet p m θ` is a
nonempty `Gδ` dense subset of `TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`. -/
theorem isGδ_and_dense_and_nonempty_baireIntersectionSet
    (p : ℕ → holomorphicFunctions (⊤ : Opens ℂ))
    {m : ℕ → ℂ} (hm : ¬ Bornology.IsBounded (Set.range m)) {θ : ℕ → ℝ}
    (hθ_mem : ∀ n, θ n ∈ Set.Ico (0 : ℝ) 1) (hθ_inj : Function.Injective θ) :
    IsGδ (baireIntersectionSet p m θ) ∧
      Dense (baireIntersectionSet p m θ) ∧
      (baireIntersectionSet p m θ).Nonempty := by
  have hd := dense_baireIntersectionSet p hm hθ_mem hθ_inj
  exact ⟨isGδ_baireIntersectionSet p m θ, hd, hd.nonempty⟩

end BaireIntersection

/-! ### Section 3: Main Simultaneity Result for `simultaneousApproxSet` (`SA`) -/

section SimultaneousApproxMain

/-- For any shift sequence `m : ℕ → ℂ` and any angle sequence `θ : ℕ → ℝ`, the simultaneous
approximation set `simultaneousApproxSet m θ` is a `Gδ` subset of
`TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`. -/
theorem isGδ_simultaneousApproxSet (m : ℕ → ℂ) (θ : ℕ → ℝ) :
    IsGδ (simultaneousApproxSet m θ) := by
  rw [simultaneousApproxSet_eq_baireIntersectionSet denseRange_gaussianRatPolySeq m θ]
  exact isGδ_baireIntersectionSet gaussianRatPolySeq m θ

/-- For any complex sequence `m : ℕ → ℂ` with unbounded range and any injective sequence of angles
`θ : ℕ → ℝ` in `[0, 1)`, the simultaneous approximation set `simultaneousApproxSet m θ` belongs to
the `residual` filter of `TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`. -/
theorem simultaneousApproxSet_mem_residual {m : ℕ → ℂ}
    (hm : ¬ Bornology.IsBounded (Set.range m)) {θ : ℕ → ℝ}
    (hθ_mem : ∀ n, θ n ∈ Set.Ico (0 : ℝ) 1) (hθ_inj : Function.Injective θ) :
    simultaneousApproxSet m θ ∈ residual (holomorphicFunctions (⊤ : Opens ℂ)) := by
  rw [simultaneousApproxSet_eq_baireIntersectionSet denseRange_gaussianRatPolySeq m θ]
  exact baireIntersectionSet_mem_residual gaussianRatPolySeq hm hθ_mem hθ_inj

/-- For any complex sequence `m : ℕ → ℂ` with unbounded range and any injective sequence of angles
`θ : ℕ → ℝ` in `[0, 1)`, the simultaneous approximation set `simultaneousApproxSet m θ` is dense
in `TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`. -/
theorem dense_simultaneousApproxSet {m : ℕ → ℂ}
    (hm : ¬ Bornology.IsBounded (Set.range m)) {θ : ℕ → ℝ}
    (hθ_mem : ∀ n, θ n ∈ Set.Ico (0 : ℝ) 1) (hθ_inj : Function.Injective θ) :
    Dense (simultaneousApproxSet m θ) := by
  rw [simultaneousApproxSet_eq_baireIntersectionSet denseRange_gaussianRatPolySeq m θ]
  exact dense_baireIntersectionSet gaussianRatPolySeq hm hθ_mem hθ_inj

/-- For any complex sequence `m : ℕ → ℂ` with unbounded range and any injective sequence of angles
`θ : ℕ → ℝ` in `[0, 1)`, the simultaneous approximation set `simultaneousApproxSet m θ` is
nonempty. -/
theorem nonempty_simultaneousApproxSet {m : ℕ → ℂ}
    (hm : ¬ Bornology.IsBounded (Set.range m)) {θ : ℕ → ℝ}
    (hθ_mem : ∀ n, θ n ∈ Set.Ico (0 : ℝ) 1) (hθ_inj : Function.Injective θ) :
    (simultaneousApproxSet m θ).Nonempty :=
  (dense_simultaneousApproxSet hm hθ_mem hθ_inj).nonempty

/-- For any complex sequence `m : ℕ → ℂ` with unbounded range and any injective sequence of angles
`θ : ℕ → ℝ` in `[0, 1)`, `simultaneousApproxSet m θ` is a nonempty `Gδ` dense subset of
`TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`. -/
theorem isGδ_and_dense_and_nonempty_simultaneousApproxSet {m : ℕ → ℂ}
    (hm : ¬ Bornology.IsBounded (Set.range m)) {θ : ℕ → ℝ}
    (hθ_mem : ∀ n, θ n ∈ Set.Ico (0 : ℝ) 1) (hθ_inj : Function.Injective θ) :
    IsGδ (simultaneousApproxSet m θ) ∧
      Dense (simultaneousApproxSet m θ) ∧
      (simultaneousApproxSet m θ).Nonempty := by
  have hd := dense_simultaneousApproxSet hm hθ_mem hθ_inj
  exact ⟨isGδ_simultaneousApproxSet m θ, hd, hd.nonempty⟩

end SimultaneousApproxMain

/-! ### Section 4: Simultaneous Operator-Limit System and Universal Sets `E_v`, `E` -/

section UniversalCorollaries

/-- Given a complex sequence `m : ℕ → ℂ` with unbounded range, an injective sequence of angles
`θ : ℕ → ℝ` in `[0, 1)`, and any target entire function `g`, there exist an entire function `x`
and an index sequence `lam : ℕ → ℕ` such that `dirTranslationOp (m (lam n)) (θ v) x` converges to
`g` in `TauCeti.holomorphicFunctions (⊤ : Opens ℂ)` simultaneously for every `v : ℕ`. -/
theorem exists_entire_and_index_seq_tendsto_dirTranslationOp {m : ℕ → ℂ}
    (hm : ¬ Bornology.IsBounded (Set.range m)) {θ : ℕ → ℝ}
    (hθ_mem : ∀ n, θ n ∈ Set.Ico (0 : ℝ) 1) (hθ_inj : Function.Injective θ)
    (g : holomorphicFunctions (⊤ : Opens ℂ)) :
    ∃ (x : holomorphicFunctions (⊤ : Opens ℂ)) (lam : ℕ → ℕ),
      ∀ v : ℕ, Filter.Tendsto
        (fun n ↦ dirTranslationOp (m (lam n)) (θ v) x) Filter.atTop (nhds g) := by
  obtain ⟨x, hx⟩ := nonempty_simultaneousApproxSet hm hθ_mem hθ_inj
  obtain ⟨lam, hlam⟩ :=
    (mem_simultaneousApproxSet_iff_tendsto_dirTranslationOp m θ x).mp hx g
  exact ⟨x, lam, hlam⟩

/-- For any shift sequence `m : ℕ → ℂ` and any angle `θ : ℝ`, the single-angle universal
translation set `singleAngleUniversalSet m θ` is a `Gδ` subset of
`TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`. -/
theorem isGδ_singleAngleUniversalSet (m : ℕ → ℂ) (θ : ℝ) :
    IsGδ (singleAngleUniversalSet m θ) := by
  let X := holomorphicFunctions (⊤ : Opens ℂ)
  have := secondCountableTopology_entire
  let B : Set (Set X) := {o | o ∈ TopologicalSpace.countableBasis X ∧ o.Nonempty}
  have hB_cnt : B.Countable :=
    (TopologicalSpace.countable_countableBasis X).mono fun _ ho ↦ ho.1
  have : Countable B := hB_cnt.to_subtype
  have hEq : singleAngleUniversalSet m θ =
      ⋂ o : B, ⋃ n : ℕ, (dirTranslationOp (m n) θ) ⁻¹' o.1 := by
    ext f
    rw [mem_singleAngleUniversalSet_iff,
      (TopologicalSpace.isBasis_countableBasis X).dense_iff]
    simp only [B, Set.mem_iInter, Set.mem_iUnion, Set.mem_preimage, Subtype.forall,
      Set.mem_ofPred_eq, and_imp]
    refine forall₃_congr fun o _ _ ↦ ?_
    constructor
    · rintro ⟨_, hx, n, rfl⟩
      exact ⟨n, hx⟩
    · rintro ⟨n, hn⟩
      exact ⟨dirTranslationOp (m n) θ f, hn, n, rfl⟩
  rw [hEq]
  refine .iInter fun o ↦ ?_
  have ho_open : IsOpen o.1 :=
    (TopologicalSpace.isBasis_countableBasis X).isOpen o.2.1
  exact (isOpen_iUnion fun n ↦ ho_open.preimage (dirTranslationOp (m n) θ).continuous).isGδ

/-- For any shift sequence `m : ℕ → ℂ` and any angle sequence `θ : ℕ → ℝ`, the common individual
universal set `commonIndividualUniversalSet m θ` is a `Gδ` subset of
`TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`. -/
theorem isGδ_commonIndividualUniversalSet (m : ℕ → ℂ) (θ : ℕ → ℝ) :
    IsGδ (commonIndividualUniversalSet m θ) := by
  rw [commonIndividualUniversalSet_def]
  exact .iInter fun v ↦ isGδ_singleAngleUniversalSet m (θ v)

/-- For any complex sequence `m : ℕ → ℂ` with unbounded range and any angle `θ : ℝ`, the
single-angle universal translation set `singleAngleUniversalSet m θ` is dense in
`TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`. -/
theorem dense_singleAngleUniversalSet {m : ℕ → ℂ}
    (hm : ¬ Bornology.IsBounded (Set.range m)) (θ : ℝ) :
    Dense (singleAngleUniversalSet m θ) := by
  let m' : ℕ → ℂ := fun s ↦ dirTranslationShift (m s) θ
  have hm' : ¬ Bornology.IsBounded (Set.range m') := by
    refine not_isBounded_range_of_forall_exists_lt_norm fun R ↦ ?_
    obtain ⟨s, hs⟩ := exists_lt_norm_of_not_isBounded_range hm R
    refine ⟨s, ?_⟩
    simpa only [m', norm_dirTranslationShift] using hs
  let θ₀ : ℕ → ℝ := fun k ↦ (k : ℝ) / ((k : ℝ) + 1)
  have hθ₀_mem : ∀ k, θ₀ k ∈ Set.Ico (0 : ℝ) 1 := by
    intro k
    rw [Set.mem_Ico]
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    exact ⟨by positivity, (div_lt_one hk).mpr (by linarith)⟩
  have hθ₀_inj : Function.Injective θ₀ := by
    intro a b hab
    have ha : ((a : ℝ) + 1) ≠ 0 := by positivity
    have hb : ((b : ℝ) + 1) ≠ 0 := by positivity
    have hmul : (a : ℝ) * ((b : ℝ) + 1) = (b : ℝ) * ((a : ℝ) + 1) :=
      (div_eq_div_iff ha hb).mp hab
    have heq : (a : ℝ) = (b : ℝ) := by linarith
    exact_mod_cast heq
  refine (dense_simultaneousApproxSet hm' hθ₀_mem hθ₀_inj).mono ?_
  intro f hf
  have hf_common := simultaneousApproxSet_subset_commonIndividualUniversalSet m' θ₀ hf
  have hf0 := (mem_commonIndividualUniversalSet_iff m' θ₀ f).mp hf_common 0
  rw [mem_singleAngleUniversalSet_iff]
  have hOp : ∀ n : ℕ, dirTranslationOp (m' n) (θ₀ 0) = dirTranslationOp (m n) θ := by
    intro n
    have hθ0 : θ₀ 0 = 0 := by simp [θ₀]
    rw [hθ0, dirTranslationOp_def, dirTranslationShift_zero_right, ← dirTranslationOp_def]
  simpa only [hOp] using hf0

/-- For any complex sequence `m : ℕ → ℂ` with unbounded range and any sequence of angles
`θ : ℕ → ℝ`, the common individual universal set `commonIndividualUniversalSet m θ` is a nonempty
`Gδ` dense subset of `TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`. -/
theorem isGδ_and_dense_commonIndividualUniversalSet {m : ℕ → ℂ}
    (hm : ¬ Bornology.IsBounded (Set.range m)) (θ : ℕ → ℝ) :
    IsGδ (commonIndividualUniversalSet m θ) ∧
      Dense (commonIndividualUniversalSet m θ) ∧
      (commonIndividualUniversalSet m θ).Nonempty := by
  have := baireSpace_entire
  have hres : commonIndividualUniversalSet m θ ∈
      residual (holomorphicFunctions (⊤ : Opens ℂ)) := by
    rw [commonIndividualUniversalSet_def, countable_iInter_mem]
    intro v
    exact residual_of_dense_Gδ (isGδ_singleAngleUniversalSet m (θ v))
      (dense_singleAngleUniversalSet hm (θ v))
  have hd : Dense (commonIndividualUniversalSet m θ) := dense_of_mem_residual hres
  exact ⟨isGδ_commonIndividualUniversalSet m θ, hd, hd.nonempty⟩

end UniversalCorollaries

/-! ### Section 5: Concrete Intended-Domain Joint Non-Vacuity Witness -/

section ConcreteWitness

/-- Explicit harmonic sequence of angle parameters `v ↦ 1 / (v + 2)` in `[0, 1)`. -/
noncomputable def harmonicAngleSeq (v : ℕ) : ℝ :=
  1 / ((v : ℝ) + 2)

/-- Definitional unfolding of `Papers.arxiv_2202_09654.harmonicAngleSeq`. -/
theorem harmonicAngleSeq_def :
    harmonicAngleSeq = fun v : ℕ ↦ 1 / ((v : ℝ) + 2) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2202_09654.harmonicAngleSeq`. -/
@[simp, grind =]
theorem harmonicAngleSeq_apply (v : ℕ) :
    harmonicAngleSeq v = 1 / ((v : ℝ) + 2) :=
  rfl

/-- Every term of `harmonicAngleSeq` belongs to the half-open interval `[0, 1)`. -/
theorem harmonicAngleSeq_mem_Ico (v : ℕ) :
    harmonicAngleSeq v ∈ Set.Ico (0 : ℝ) 1 := by
  rw [harmonicAngleSeq_apply, Set.mem_Ico]
  have hv : (0 : ℝ) < (v : ℝ) + 2 := by positivity
  exact ⟨by positivity, (div_lt_one hv).mpr (by linarith [Nat.cast_nonneg (α := ℝ) v])⟩

/-- The sequence `harmonicAngleSeq` of harmonic angle parameters is injective. -/
theorem injective_harmonicAngleSeq : Function.Injective harmonicAngleSeq := by
  intro a b hab
  rw [harmonicAngleSeq_apply, harmonicAngleSeq_apply] at hab
  have ha : ((a : ℝ) + 2) ≠ 0 := by positivity
  have hb : ((b : ℝ) + 2) ≠ 0 := by positivity
  have hmul : 1 * ((b : ℝ) + 2) = 1 * ((a : ℝ) + 2) := (div_eq_div_iff ha hb).mp hab
  have heq : (a : ℝ) = (b : ℝ) := by linarith
  exact_mod_cast heq

/-- Explicit diagonal complex shift sequence `s ↦ (s + 1) * (1 + i)` with unbounded range in `ℂ`. -/
def diagonalShiftSeq (s : ℕ) : ℂ :=
  ((s + 1 : ℕ) : ℂ) * (1 + Complex.I)

/-- Definitional unfolding of `Papers.arxiv_2202_09654.diagonalShiftSeq`. -/
theorem diagonalShiftSeq_def :
    diagonalShiftSeq = fun s : ℕ ↦ ((s + 1 : ℕ) : ℂ) * (1 + Complex.I) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2202_09654.diagonalShiftSeq`. -/
@[simp, grind =]
theorem diagonalShiftSeq_apply (s : ℕ) :
    diagonalShiftSeq s = ((s + 1 : ℕ) : ℂ) * (1 + Complex.I) :=
  rfl

/-- The diagonal complex shift sequence `diagonalShiftSeq` has unbounded range in `ℂ`. -/
theorem not_isBounded_range_diagonalShiftSeq :
    ¬ Bornology.IsBounded (Set.range diagonalShiftSeq) := by
  refine not_isBounded_range_of_forall_exists_lt_norm fun R ↦ ?_
  let s : ℕ := ⌈max R 0⌉₊
  refine ⟨s, ?_⟩
  have h1I : (1 : ℝ) ≤ ‖(1 : ℂ) + Complex.I‖ := by
    have hre : ((1 : ℂ) + Complex.I).re = 1 := by simp
    linarith [Complex.re_le_norm ((1 : ℂ) + Complex.I)]
  have hs_norm : ((s : ℝ) + 1) ≤ ‖diagonalShiftSeq s‖ := by
    rw [diagonalShiftSeq_apply, norm_mul, Complex.norm_natCast]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) s]
  have hR_le : R ≤ (s : ℝ) := (le_max_left R 0).trans (Nat.le_ceil (max R 0))
  linarith

/-- Concrete joint instantiation: for the unbounded diagonal shift sequence `diagonalShiftSeq` and
the injective `[0, 1)`-valued angle sequence `harmonicAngleSeq`, the simultaneous approximation set
`simultaneousApproxSet diagonalShiftSeq harmonicAngleSeq` is a nonempty `Gδ` dense subset of
`TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`. -/
theorem simultaneousApproxSet_diagonal_harmonic_nonempty_dense_gdelta :
    IsGδ (simultaneousApproxSet diagonalShiftSeq harmonicAngleSeq) ∧
      Dense (simultaneousApproxSet diagonalShiftSeq harmonicAngleSeq) ∧
      (simultaneousApproxSet diagonalShiftSeq harmonicAngleSeq).Nonempty :=
  isGδ_and_dense_and_nonempty_simultaneousApproxSet
    not_isBounded_range_diagonalShiftSeq
    harmonicAngleSeq_mem_Ico
    injective_harmonicAngleSeq

end ConcreteWitness

end Papers.arxiv_2202_09654
