module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqian Guo, Zhitao Li, "Robust Set
   Stability of Logic Dynamical Systems with respect to Uncertain Switching", arXiv:2210.01015
   (v1), https://arxiv.org/abs/2210.01015. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01015.RobustStability
public import Papers.arxiv_2210_01015.RatioOneMatrix

/-!
# LRIS-Based Criteria, Ratio-One Stability Theorems, and Stability Hierarchy

This module formalizes Section 5.2 (`LRIS-based Results`), Section 6.2 (`Asymptotical Stability
with Ratio One`), Section 6.3 (`Finite-time Stability with Ratio One`), and Section 7
(`Relations between Different Robust Stabilities`) of Yuqian Guo and
Zhitao Li, "Robust Set Stability of Logic Dynamical Systems with respect to Uncertain Switching"
(`arXiv:2210.01015v1`):

- **LRIS-based uniform robust stability criteria (Section 5.2)**:
  - `SwitchedLDS.loops_subset_lris_of_isUniformlyRobustlyStable`: under uniform
    robust $\mathcal M$-stability, every loop vertex of the STG belongs to $I(\mathcal M)$.
  - `SwitchedLDS.isUniformlyRobustlyStable_iff_isRobustlyStable_of_isRobustlyInvariant`:
    equivalence of uniform robust and robust $\mathcal C$-stability when
    $\mathcal C$ is robustly invariant.
  - `SwitchedLDS.isUniformlyRobustlyStable_lris_tfae`,
    `SwitchedLDS.isUniformlyRobustlyStable_iff_isUniformlyRobustlyStable_lris`, and
    `SwitchedLDS.isUniformlyRobustlyStable_iff_isRobustlyStable_lris`:
    three-way equivalence between uniform robust $\mathcal M$-stability, uniform robust
    $I(\mathcal M)$-stability, and robust $I(\mathcal M)$-stability.
  - `SwitchedLDS.isUniformlyRobustlyStable_iff_isRobustlyStable_of_subsingleton`: equivalence of
    uniform robust and robust $\mathcal M$-stability in the
    uncertainty-free case (`Subsingleton (Fin m)`).
- **Asymptotical stability with ratio one (Section 6.2)**:
  - `SwitchedLDS.isAsymptoticallyStableRatioOne_iff_isAsymptoticallyStableInDist` and
    `SwitchedLDS.isAsymptoticallyStableRatioOne_iff_isAsymptoticallyStableRandom`: equivalence
    between asymptotical $\mathcal M$-stability with ratio
    one and asymptotical $\mathcal M$-stability in distribution / under random switching.
  - `SwitchedLDS.forall_exists_stgHasPath_lris_iff`,
    `SwitchedLDS.isAsymptoticallyStableRatioOne_lris_tfae`,
    `SwitchedLDS.isAsymptoticallyStableRatioOne_iff_lris`, and
    `SwitchedLDS.isAsymptoticallyStableRatioOne_iff_reachMat_lris_pos`:
    three-way equivalence between asymptotical $\mathcal M$-stability with ratio one,
    asymptotical $I(\mathcal M)$-stability with ratio one, and STG reachability of $I(\mathcal M)$
    from every state ($I(\mathcal M) \neq \emptyset$ and $\sum_{i \in \mathrm{Idx}(I(\mathcal M))}
    [\mathbf R]_{i,j} > 0$ for all $j$).
- **Finite-time stability with ratio one (Section 6.3)**:
  - `SwitchedLDS.isFiniteTimeStableRatioOne_tfae` and
    `SwitchedLDS.isFiniteTimeStableRatioOne_iff_isFiniteTimeStableRandom`: equivalence between
    finite-time $\mathcal M$-stability with ratio
    one, uniform robust $\mathcal M$-stability, and finite-time $\mathcal M$-stability under
    random switching.
  - `SwitchedLDS.isFiniteTimeStableRatioOne_reachability_tfae`,
    `SwitchedLDS.isFiniteTimeStableRatioOne_iff_reachMat_eq_zero`, and
    `SwitchedLDS.isFiniteTimeStableRatioOne_iff_reachMat_lris_diag_eq_zero`: three-way
    equivalence with off-target unreachability from
    self-reachable states and self-unreachability outside $I(\mathcal M)$.
  - `SwitchedLDS.pls_isFiniteTimeStableProbOne_iff_loops_subset_lris` and
    `SwitchedLDS.isFiniteTimeStableRandom_iff_loops_subset_lris`:
    finite-time $\mathcal M$-stability with probability one / under random switching iff all STG
    loops lie in $I(\mathcal M)$.
- **Relations between different robust stabilities (Section 7)**:
  - `SwitchedLDS.isUniformlyRobustlyStable_iff_isRobustlyStable_singleton`,
    `SwitchedLDS.isUniformlyRobustlyStable_iff_isRobustlyStable_invariant`, and
    `SwitchedLDS.isUniformlyRobustlyStable_iff_isRobustlyStable_subsingleton`: the three
    sufficient conditions (singleton target, robustly invariant target, uncertainty-free system)
    under which robust and uniform robust set stability coincide.
  - `SwitchedLDS.IsRobustlyStable.isAsymptoticallyStableRatioOne`:
    robust $\mathcal M$-stability implies asymptotical $\mathcal M$-stability with ratio one,
    proved directly via the forward-reachable invariant subset in $\mathcal M$ without the invalid
    intermediate claim in the source proof.

## Source correspondence

- `ForArXiv.tex` (`arXiv:2210.01015v1`, Sections 5.2, 6.2, 6.3, 7):
  - Section 5.2, `\label{lemma1}`:
    `SwitchedLDS.loops_subset_lris_of_isUniformlyRobustlyStable`.
  - Section 5.2, `\label{lemma2}`:
    `SwitchedLDS.isUniformlyRobustlyStable_iff_isRobustlyStable_of_isRobustlyInvariant`.
  - Section 5.2, `\label{Theorem5}`: `SwitchedLDS.isUniformlyRobustlyStable_lris_tfae`,
    `SwitchedLDS.isUniformlyRobustlyStable_iff_isUniformlyRobustlyStable_lris`,
    `SwitchedLDS.isUniformlyRobustlyStable_iff_isRobustlyStable_lris`.
  - Section 5.2, `\label{remark1}`:
    `SwitchedLDS.isUniformlyRobustlyStable_iff_isRobustlyStable_of_subsingleton`.
  - Section 6.2, `\label{Prop220320-1}`:
    `SwitchedLDS.isAsymptoticallyStableRatioOne_iff_isAsymptoticallyStableInDist`,
    `SwitchedLDS.isAsymptoticallyStableRatioOne_iff_isAsymptoticallyStableRandom`.
  - Section 6.2, `\label{theorem6}`: `SwitchedLDS.forall_exists_stgHasPath_lris_iff`,
    `SwitchedLDS.isAsymptoticallyStableRatioOne_lris_tfae`,
    `SwitchedLDS.isAsymptoticallyStableRatioOne_iff_lris`,
    `SwitchedLDS.isAsymptoticallyStableRatioOne_iff_reachMat_lris_pos`.
  - Section 6.3, `\label{Prop220322-1}`: `SwitchedLDS.isFiniteTimeStableRatioOne_tfae`,
    `SwitchedLDS.isFiniteTimeStableRatioOne_iff_isFiniteTimeStableRandom`.
  - Section 6.3, `\label{Theorem220322-1}`:
    `SwitchedLDS.isFiniteTimeStableRatioOne_reachability_tfae`,
    `SwitchedLDS.isFiniteTimeStableRatioOne_iff_reachMat_eq_zero`,
    `SwitchedLDS.isFiniteTimeStableRatioOne_iff_reachMat_lris_diag_eq_zero`.
  - Section 6.3, `\label{corollary220322-1}`:
    `SwitchedLDS.pls_isFiniteTimeStableProbOne_iff_loops_subset_lris`,
    `SwitchedLDS.isFiniteTimeStableRandom_iff_loops_subset_lris`.
  - Section 7, `\label{SubSecRelations}` (a)--(c) and `\label{Proposition7}`:
    `SwitchedLDS.isUniformlyRobustlyStable_iff_isRobustlyStable_singleton`,
    `SwitchedLDS.isUniformlyRobustlyStable_iff_isRobustlyStable_invariant`,
    `SwitchedLDS.isUniformlyRobustlyStable_iff_isRobustlyStable_subsingleton`,
    `SwitchedLDS.IsRobustlyStable.isAsymptoticallyStableRatioOne`.

## Formalization Notes

In the proof of `\label{Proposition7}` (`ForArXiv.tex`, lines 862--866), the source claims that
whenever a trajectory satisfies $x(t; x_0, \sigma) \in \mathcal M$ for all $t > T(x_0, \sigma)$,
any state $x(t_1; x_0, \sigma)$ with $t_1 > T(x_0, \sigma)$ must lie in the LRIS $I(\mathcal M)$.
That intermediate step is false (since $x(t_1; x_0, \sigma)$ may stay in $\mathcal M$ under
$\sigma$ while having a path into $\mathcal M^c$ under another switching signal). The statement
`SwitchedLDS.IsRobustlyStable.isAsymptoticallyStableRatioOne` itself is true and is proved here
directly by showing that for every initial state $x_0$, the set of states reachable from $x_0$
whose entire forward-reachable closure lies in $\mathcal M$ is nonempty and contained in
$I(\mathcal M)$.
-/

@[expose] public section

open scoped BigOperators Matrix
open Filter TauCeti

namespace Papers.arxiv_2210_01015

/-! ### 1. LRIS-Based Uniform Robust Stability Criteria (Section 5.2) -/

section LRISCriteria

/-- If `sys` is uniformly robustly `M`-stable, then every vertex lying on a directed loop in
`sys.stg` belongs to the largest robustly invariant subset `sys.lris M`. -/
theorem SwitchedLDS.loops_subset_lris_of_isUniformlyRobustlyStable {n m : ℕ}
    (sys : SwitchedLDS n m) (M : Set (LogicState n))
    (hURS : sys.IsUniformlyRobustlyStable M) :
    ∀ x : LogicState n, sys.stgHasPath x x → x ∈ sys.lris M := by
  rcases m with _ | m
  · intro x hloop
    rw [sys.stgHasPath_def] at hloop
    cases hloop with
    | single h =>
        rw [sys.stg_adj_iff_gammaMat_pos, sys.gammaMat_apply] at h
        simp at h
    | tail _ h =>
        rw [sys.stg_adj_iff_gammaMat_pos, sys.gammaMat_apply] at h
        simp at h
  · have hm : 0 < m + 1 := Nat.succ_pos m
    intro x hloop
    rw [sys.mem_lris_iff hm]
    refine ⟨(sys.isRobustlyStable_iff_loops_subset M).mp hURS.isRobustlyStable x hloop,
      fun y hy ↦ ?_⟩
    by_contra hyM
    have hself : sys.IsSelfReachable x := (sys.stgHasPath_self_iff_isSelfReachable hm x).mp hloop
    exact (sys.isUniformlyRobustlyStable_iff_forall_not_isReachable M).mp hURS x hself y hyM hy

/-- If `C` is a robustly invariant subset of `sys`, then uniform robust `C`-stability is
equivalent to robust `C`-stability. -/
theorem SwitchedLDS.isUniformlyRobustlyStable_iff_isRobustlyStable_of_isRobustlyInvariant
    {n m : ℕ} (sys : SwitchedLDS n m) (C : Set (LogicState n))
    (hC : sys.IsRobustlyInvariant C) :
    sys.IsUniformlyRobustlyStable C ↔ sys.IsRobustlyStable C := by
  refine ⟨fun h ↦ h.isRobustlyStable, fun hRS ↦ ?_⟩
  rcases m with _ | m
  · rw [sys.isUniformlyRobustlyStable_def]
    exact ⟨1, Nat.one_pos, fun _ σ _ _ ↦ (σ 0).elim0⟩
  · have hm : 0 < m + 1 := Nat.succ_pos m
    rw [sys.isUniformlyRobustlyStable_iff_forall_not_isReachable]
    intro x₀ hself x₁ hx₁ hreach
    have hx₀C : x₀ ∈ C := by
      by_contra hx₀_compl
      exact (sys.isRobustlyStable_iff_forall_not_isSelfReachable C).mp hRS x₀ hx₀_compl hself
    have hx₀_lris : x₀ ∈ sys.lris C :=
      sys.subset_lris_of_isRobustlyInvariant (fun _ h ↦ h) hC hx₀C
    exact hx₁ (((sys.mem_lris_iff hm C x₀).mp hx₀_lris).2 x₁ hreach)

/-- Three-way equivalence (`List.TFAE`) for uniform robust `M`-stability in terms of the largest
robustly invariant subset `sys.lris M`: uniform robust `M`-stability, uniform robust
`sys.lris M`-stability, and robust `sys.lris M`-stability. -/
theorem SwitchedLDS.isUniformlyRobustlyStable_lris_tfae {n m : ℕ}
    (sys : SwitchedLDS n m) (M : Set (LogicState n)) :
    List.TFAE
      [ sys.IsUniformlyRobustlyStable M,
        sys.IsUniformlyRobustlyStable (sys.lris M),
        sys.IsRobustlyStable (sys.lris M) ] := by
  tfae_have 1 → 3 := fun h ↦
    (sys.isRobustlyStable_iff_loops_subset (sys.lris M)).mpr
      (sys.loops_subset_lris_of_isUniformlyRobustlyStable M h)
  tfae_have 3 ↔ 2 :=
    (sys.isUniformlyRobustlyStable_iff_isRobustlyStable_of_isRobustlyInvariant
      (sys.lris M) (sys.isRobustlyInvariant_lris M)).symm
  tfae_have 2 → 1 := by
    intro h
    rw [sys.isUniformlyRobustlyStable_def] at h ⊢
    obtain ⟨T, hT, hmem⟩ := h
    exact ⟨T, hT, fun x₀ σ t ht ↦ sys.lris_subset M (hmem x₀ σ t ht)⟩
  tfae_finish

/-- `sys` is uniformly robustly `M`-stable iff `sys` is uniformly robustly
`sys.lris M`-stable. -/
theorem SwitchedLDS.isUniformlyRobustlyStable_iff_isUniformlyRobustlyStable_lris {n m : ℕ}
    (sys : SwitchedLDS n m) (M : Set (LogicState n)) :
    sys.IsUniformlyRobustlyStable M ↔ sys.IsUniformlyRobustlyStable (sys.lris M) :=
  (sys.isUniformlyRobustlyStable_lris_tfae M).out 1 2

/-- `sys` is uniformly robustly `M`-stable iff `sys` is robustly `sys.lris M`-stable. -/
theorem SwitchedLDS.isUniformlyRobustlyStable_iff_isRobustlyStable_lris {n m : ℕ}
    (sys : SwitchedLDS n m) (M : Set (LogicState n)) :
    sys.IsUniformlyRobustlyStable M ↔ sys.IsRobustlyStable (sys.lris M) :=
  (sys.isUniformlyRobustlyStable_lris_tfae M).out 1 3

/-- In the uncertainty-free case (`Subsingleton (Fin m)`), uniform robust `M`-stability is
equivalent to robust `M`-stability. -/
theorem SwitchedLDS.isUniformlyRobustlyStable_iff_isRobustlyStable_of_subsingleton {n m : ℕ}
    (sys : SwitchedLDS n m) [Subsingleton (Fin m)] (M : Set (LogicState n)) :
    sys.IsUniformlyRobustlyStable M ↔ sys.IsRobustlyStable M := by
  refine ⟨fun h ↦ h.isRobustlyStable, fun hRS ↦ ?_⟩
  rcases m with _ | m
  · rw [sys.isUniformlyRobustlyStable_def]
    exact ⟨1, Nat.one_pos, fun _ σ _ _ ↦ (σ 0).elim0⟩
  · classical
    let σ₀ : ℕ → Fin (m + 1) := fun _ ↦ ⟨0, Nat.succ_pos m⟩
    have hT : ∀ x₀ : LogicState n, ∃ T : ℕ, ∀ t : ℕ, T < t → sys.traj t x₀ σ₀ ∈ M := by
      intro x₀
      obtain ⟨T, _, hM⟩ := hRS x₀ σ₀
      exact ⟨T, hM⟩
    let Tmax : ℕ := Finset.univ.sup fun x₀ : LogicState n ↦ Nat.find (hT x₀)
    rw [sys.isUniformlyRobustlyStable_def]
    refine ⟨Tmax + 1, Nat.succ_pos Tmax, fun x₀ σ t ht ↦ ?_⟩
    have hσ : σ = σ₀ := funext fun _ ↦ Subsingleton.elim _ _
    rw [hσ]
    have hle : Nat.find (hT x₀) ≤ Tmax :=
      Finset.le_sup (f := fun x : LogicState n ↦ Nat.find (hT x)) (Finset.mem_univ x₀)
    exact Nat.find_spec (hT x₀) t (lt_of_le_of_lt hle (Nat.lt_of_succ_lt ht))

end LRISCriteria

/-! ### 2. Asymptotical Stability with Ratio One (Section 6.2) -/

section AsymptoticalStabilityRatioOne

private theorem SwitchedLDS.isAsymptoticallyStableRatioOne_iff_uniform_pls {n m : ℕ}
    (sys : SwitchedLDS n m) (hm : 0 < m) (M : Set (LogicState n)) :
    sys.IsAsymptoticallyStableRatioOne M ↔
      PLS.IsAsymptoticallyStableInDist sys (@PDV.uniform m ⟨hm.ne'⟩).toPDV M := by
  classical
  let p₀ : PosPDV m := @PDV.uniform m ⟨hm.ne'⟩
  rw [sys.isAsymptoticallyStableRatioOne_iff_tendsto, PLS.isAsymptoticallyStableInDist_def]
  refine forall_congr' fun x₀ ↦ ?_
  have hEq :
      (fun k : ℕ ↦ sys.reachableRatioSet k x₀ M) =
        fun k : ℕ ↦ (sys.plsChainLaw p₀.toPDV x₀).real {w | w k ∈ M} := by
    ext k
    rw [sys.reachableRatioSet_eq_sum, sys.plsChainLaw_real_set]
    refine Finset.sum_congr (by ext; simp) fun y _ ↦ ?_
    have hunif : sys.plsMatrix p₀.toPDV = sys.gammaMat :=
      @SwitchedLDS.plsMatrix_uniform n m sys ⟨hm.ne'⟩
    rw [hunif, sys.gammaMat_pow_apply, deltaState_idx, deltaState_idx]
  exact iff_of_eq (congrArg (fun f ↦ Filter.Tendsto f Filter.atTop (nhds 1)) hEq)

/-- For `0 < m` and any strictly positive PDV `p : PosPDV m`, `sys` is asymptotically
`M`-stable with ratio one iff the induced PLS is asymptotically `M`-stable in distribution. -/
theorem SwitchedLDS.isAsymptoticallyStableRatioOne_iff_isAsymptoticallyStableInDist
    {n m : ℕ} (sys : SwitchedLDS n m) (hm : 0 < m) (p : PosPDV m)
    (M : Set (LogicState n)) :
    sys.IsAsymptoticallyStableRatioOne M ↔ PLS.IsAsymptoticallyStableInDist sys p.toPDV M := by
  let p₀ : PosPDV m := @PDV.uniform m ⟨hm.ne'⟩
  exact (sys.isAsymptoticallyStableRatioOne_iff_uniform_pls hm M).trans
    ((sys.pls_isAsymptoticallyStableInDist_iff_forall_exists_path_lris hm p₀ M).trans
      (sys.pls_isAsymptoticallyStableInDist_iff_forall_exists_path_lris hm p M).symm)

/-- For `0 < m`, `sys` is asymptotically `M`-stable with ratio one iff `sys` is asymptotically
`M`-stable under random switching. -/
theorem SwitchedLDS.isAsymptoticallyStableRatioOne_iff_isAsymptoticallyStableRandom
    {n m : ℕ} (sys : SwitchedLDS n m) (hm : 0 < m) (M : Set (LogicState n)) :
    sys.IsAsymptoticallyStableRatioOne M ↔ sys.IsAsymptoticallyStableRandom M := by
  rw [sys.isAsymptoticallyStableRandom_def]
  refine ⟨fun h p ↦ (sys.isAsymptoticallyStableRatioOne_iff_isAsymptoticallyStableInDist
    hm p M).mp h, fun h ↦ ?_⟩
  let p₀ : PosPDV m := @PDV.uniform m ⟨hm.ne'⟩
  exact (sys.isAsymptoticallyStableRatioOne_iff_isAsymptoticallyStableInDist hm p₀ M).mpr (h p₀)

/-- For `0 < n` and `0 < m`, every vertex in `sys.stg` has a directed path to `sys.lris M` iff
`sys.lris M` is nonempty and every column of the reachability matrix `sys.reachMat` has positive
sum over indices in `sys.lris M`. -/
theorem SwitchedLDS.forall_exists_stgHasPath_lris_iff {n m : ℕ}
    (sys : SwitchedLDS n m) (hn : 0 < n) (hm : 0 < m) (M : Set (LogicState n)) :
    (∀ x : LogicState n, ∃ y ∈ sys.lris M, sys.stgHasPath x y) ↔
      (sys.lris M).Nonempty ∧
        ∀ j : Fin n, 0 < ∑ i ∈
          (by classical exact Finset.univ.filter fun i : Fin n ↦ deltaState n i ∈ sys.lris M),
          sys.reachMat i j := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ deltaState n i ∈ sys.lris M)
  have hS_eq :
      (by classical exact Finset.univ.filter fun i : Fin n ↦ deltaState n i ∈ sys.lris M) =
        S := by
    ext i
    simp [S]
  rw [hS_eq]
  constructor
  · intro h
    refine ⟨?_, fun j ↦ ?_⟩
    · obtain ⟨y, hy, _⟩ := h (deltaState n ⟨0, hn⟩)
      exact ⟨y, hy⟩
    · obtain ⟨y, hy, hpath⟩ := h (deltaState n j)
      have hi : idx y ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [deltaState_idx] using hy⟩
      have hreach : sys.IsReachable (deltaState n j) (deltaState n (idx y)) := by
        rw [← sys.stgHasPath_iff_isReachable hm]
        simpa only [deltaState_idx] using hpath
      have hpos : 0 < sys.reachMat (idx y) j :=
        (sys.isReachable_iff_reachMat_pos hm (idx y) j).mp hreach
      exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun r _ ↦ sys.reachMat_nonneg r j) hi)
  · rintro ⟨_, hsum⟩ x
    have hpos_sum : 0 < ∑ i ∈ S, sys.reachMat i (idx x) := hsum (idx x)
    obtain ⟨i, hi, hpos⟩ :=
      (Finset.sum_pos_iff_of_nonneg (fun r _ ↦ sys.reachMat_nonneg r (idx x))).mp hpos_sum
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hreach : sys.IsReachable x (deltaState n i) := by
      have h := (sys.isReachable_iff_reachMat_pos hm i (idx x)).mpr hpos
      simpa only [deltaState_idx] using h
    exact ⟨deltaState n i, hi, (sys.stgHasPath_iff_isReachable hm x (deltaState n i)).mpr hreach⟩

/-- Three-way equivalence (`List.TFAE`) for asymptotical `M`-stability with ratio one when `0 < n`
and `0 < m`: asymptotical `M`-stability with ratio one, asymptotical `sys.lris M`-stability with
ratio one, and nonemptiness of `sys.lris M` together with column-sum positivity of `sys.reachMat`
over `sys.lris M`. -/
theorem SwitchedLDS.isAsymptoticallyStableRatioOne_lris_tfae {n m : ℕ}
    (sys : SwitchedLDS n m) (hn : 0 < n) (hm : 0 < m) (M : Set (LogicState n)) :
    List.TFAE
      [ sys.IsAsymptoticallyStableRatioOne M,
        sys.IsAsymptoticallyStableRatioOne (sys.lris M),
        (sys.lris M).Nonempty ∧
          ∀ j : Fin n, 0 < ∑ i ∈
            (by classical exact Finset.univ.filter fun i : Fin n ↦ deltaState n i ∈ sys.lris M),
            sys.reachMat i j ] := by
  let p₀ : PosPDV m := @PDV.uniform m ⟨hm.ne'⟩
  have h1_path :
      sys.IsAsymptoticallyStableRatioOne M ↔
        ∀ x : LogicState n, ∃ y ∈ sys.lris M, sys.stgHasPath x y :=
    (sys.isAsymptoticallyStableRatioOne_iff_uniform_pls hm M).trans
      (sys.pls_isAsymptoticallyStableInDist_iff_forall_exists_path_lris hm p₀ M)
  have h2_path :
      sys.IsAsymptoticallyStableRatioOne (sys.lris M) ↔
        ∀ x : LogicState n, ∃ y ∈ sys.lris M, sys.stgHasPath x y := by
    have h := (sys.isAsymptoticallyStableRatioOne_iff_uniform_pls hm (sys.lris M)).trans
      (sys.pls_isAsymptoticallyStableInDist_iff_forall_exists_path_lris hm p₀ (sys.lris M))
    rwa [sys.lris_eq_self_of_isRobustlyInvariant (sys.isRobustlyInvariant_lris M)] at h
  tfae_have 1 ↔ 2 := h1_path.trans h2_path.symm
  tfae_have 1 ↔ 3 := h1_path.trans (sys.forall_exists_stgHasPath_lris_iff hn hm M)
  tfae_finish

/-- For `0 < n` and `0 < m`, `sys` is asymptotically `M`-stable with ratio one iff `sys` is
asymptotically `sys.lris M`-stable with ratio one. -/
theorem SwitchedLDS.isAsymptoticallyStableRatioOne_iff_lris {n m : ℕ}
    (sys : SwitchedLDS n m) (hn : 0 < n) (hm : 0 < m) (M : Set (LogicState n)) :
    sys.IsAsymptoticallyStableRatioOne M ↔ sys.IsAsymptoticallyStableRatioOne (sys.lris M) :=
  (sys.isAsymptoticallyStableRatioOne_lris_tfae hn hm M).out 1 2

/-- For `0 < n` and `0 < m`, `sys` is asymptotically `M`-stable with ratio one iff `sys.lris M`
is nonempty and every column of `sys.reachMat` has positive sum over `sys.lris M`. -/
theorem SwitchedLDS.isAsymptoticallyStableRatioOne_iff_reachMat_lris_pos {n m : ℕ}
    (sys : SwitchedLDS n m) (hn : 0 < n) (hm : 0 < m) (M : Set (LogicState n)) :
    sys.IsAsymptoticallyStableRatioOne M ↔
      (sys.lris M).Nonempty ∧
        ∀ j : Fin n, 0 < ∑ i ∈
          (by classical exact Finset.univ.filter fun i : Fin n ↦ deltaState n i ∈ sys.lris M),
          sys.reachMat i j :=
  (sys.isAsymptoticallyStableRatioOne_lris_tfae hn hm M).out 1 3

end AsymptoticalStabilityRatioOne

/-! ### 3. Finite-Time Stability with Ratio One (Section 6.3) -/

section FiniteTimeStabilityRatioOne

/-- Three-way equivalence (`List.TFAE`) for finite-time `M`-stability with ratio one when `0 < m`:
finite-time `M`-stability with ratio one, uniform robust `M`-stability, and finite-time
`M`-stability under random switching. -/
theorem SwitchedLDS.isFiniteTimeStableRatioOne_tfae {n m : ℕ}
    (sys : SwitchedLDS n m) (hm : 0 < m) (M : Set (LogicState n)) :
    List.TFAE
      [ sys.IsFiniteTimeStableRatioOne M,
        sys.IsUniformlyRobustlyStable M,
        sys.IsFiniteTimeStableRandom M ] := by
  let p₀ : PosPDV m := @PDV.uniform m ⟨hm.ne'⟩
  tfae_have 1 ↔ 2 := sys.isFiniteTimeStableRatioOne_iff_isUniformlyRobustlyStable hm M
  tfae_have 2 ↔ 3 := by
    rw [sys.isFiniteTimeStableRandom_def]
    refine ⟨fun h p ↦
      (sys.pls_isFiniteTimeStableProbOne_iff_isUniformlyRobustlyStable hm p M).mpr h, fun h ↦ ?_⟩
    exact (sys.pls_isFiniteTimeStableProbOne_iff_isUniformlyRobustlyStable hm p₀ M).mp (h p₀)
  tfae_finish

/-- For `0 < m`, `sys` is finite-time `M`-stable with ratio one iff `sys` is finite-time
`M`-stable under random switching. -/
theorem SwitchedLDS.isFiniteTimeStableRatioOne_iff_isFiniteTimeStableRandom {n m : ℕ}
    (sys : SwitchedLDS n m) (hm : 0 < m) (M : Set (LogicState n)) :
    sys.IsFiniteTimeStableRatioOne M ↔ sys.IsFiniteTimeStableRandom M :=
  (sys.isFiniteTimeStableRatioOne_tfae hm M).out 1 3

/-- Three-way reachability-matrix equivalence (`List.TFAE`) for finite-time `M`-stability with
ratio one when `0 < m`: finite-time `M`-stability with ratio one, vanishing of `sys.reachMat i j`
for `\boldsymbol\delta_n^i ∈ Mᶜ` and `0 < sys.reachMat j j`, and vanishing of diagonal entries
`sys.reachMat i i` outside `sys.lris M`. -/
theorem SwitchedLDS.isFiniteTimeStableRatioOne_reachability_tfae {n m : ℕ}
    (sys : SwitchedLDS n m) (hm : 0 < m) (M : Set (LogicState n)) :
    List.TFAE
      [ sys.IsFiniteTimeStableRatioOne M,
        ∀ i j : Fin n, deltaState n i ∈ Mᶜ → 0 < sys.reachMat j j → sys.reachMat i j = 0,
        ∀ i : Fin n, deltaState n i ∉ sys.lris M → sys.reachMat i i = 0 ] := by
  tfae_have 1 ↔ 2 :=
    (sys.isFiniteTimeStableRatioOne_iff_isUniformlyRobustlyStable hm M).trans
      (sys.isUniformlyRobustlyStable_iff_reachMat_eq_zero M)
  tfae_have 1 ↔ 3 :=
    (sys.isFiniteTimeStableRatioOne_iff_isUniformlyRobustlyStable hm M).trans
      ((sys.isUniformlyRobustlyStable_iff_isRobustlyStable_lris M).trans
        (sys.isRobustlyStable_iff_reachMat_diag_eq_zero (sys.lris M)))
  tfae_finish

/-- For `0 < m`, `sys` is finite-time `M`-stable with ratio one iff `sys.reachMat i j = 0` for
all `\boldsymbol\delta_n^i ∈ Mᶜ` and all `j` with `0 < sys.reachMat j j`. -/
theorem SwitchedLDS.isFiniteTimeStableRatioOne_iff_reachMat_eq_zero {n m : ℕ}
    (sys : SwitchedLDS n m) (hm : 0 < m) (M : Set (LogicState n)) :
    sys.IsFiniteTimeStableRatioOne M ↔
      ∀ i j : Fin n, deltaState n i ∈ Mᶜ → 0 < sys.reachMat j j → sys.reachMat i j = 0 :=
  (sys.isFiniteTimeStableRatioOne_reachability_tfae hm M).out 1 2

/-- For `0 < m`, `sys` is finite-time `M`-stable with ratio one iff `sys.reachMat i i = 0` for
every index `i` with `\boldsymbol\delta_n^i ∉ sys.lris M`. -/
theorem SwitchedLDS.isFiniteTimeStableRatioOne_iff_reachMat_lris_diag_eq_zero {n m : ℕ}
    (sys : SwitchedLDS n m) (hm : 0 < m) (M : Set (LogicState n)) :
    sys.IsFiniteTimeStableRatioOne M ↔
      ∀ i : Fin n, deltaState n i ∉ sys.lris M → sys.reachMat i i = 0 :=
  (sys.isFiniteTimeStableRatioOne_reachability_tfae hm M).out 1 3

/-- For `0 < m` and any strictly positive PDV `p : PosPDV m`, the induced PLS is finite-time
`M`-stable with probability one iff every directed loop in `sys.stg` lies in `sys.lris M`. -/
theorem SwitchedLDS.pls_isFiniteTimeStableProbOne_iff_loops_subset_lris {n m : ℕ}
    (sys : SwitchedLDS n m) (hm : 0 < m) (p : PosPDV m) (M : Set (LogicState n)) :
    PLS.IsFiniteTimeStableProbOne sys p.toPDV M ↔
      ∀ x : LogicState n, sys.stgHasPath x x → x ∈ sys.lris M :=
  (sys.pls_isFiniteTimeStableProbOne_iff_isUniformlyRobustlyStable hm p M).trans
    ((sys.isUniformlyRobustlyStable_iff_isRobustlyStable_lris M).trans
      (sys.isRobustlyStable_iff_loops_subset (sys.lris M)))

/-- For `0 < m`, `sys` is finite-time `M`-stable under random switching iff every directed loop
in `sys.stg` lies in `sys.lris M`. -/
theorem SwitchedLDS.isFiniteTimeStableRandom_iff_loops_subset_lris {n m : ℕ}
    (sys : SwitchedLDS n m) (hm : 0 < m) (M : Set (LogicState n)) :
    sys.IsFiniteTimeStableRandom M ↔
      ∀ x : LogicState n, sys.stgHasPath x x → x ∈ sys.lris M := by
  rw [sys.isFiniteTimeStableRandom_def]
  refine ⟨fun h ↦ ?_, fun h p ↦
    (sys.pls_isFiniteTimeStableProbOne_iff_loops_subset_lris hm p M).mpr h⟩
  let p₀ : PosPDV m := @PDV.uniform m ⟨hm.ne'⟩
  exact (sys.pls_isFiniteTimeStableProbOne_iff_loops_subset_lris hm p₀ M).mp (h p₀)

end FiniteTimeStabilityRatioOne

/-! ### 4. Relations Between Different Robust Stabilities (Section 7) -/

section StabilityRelations

/-- Sufficient condition (a) for equivalence of robust and uniform robust set stability: the
destination set `M = {x₀}` is a singleton. -/
theorem SwitchedLDS.isUniformlyRobustlyStable_iff_isRobustlyStable_singleton {n m : ℕ}
    (sys : SwitchedLDS n m) (M : Set (LogicState n)) (x₀ : LogicState n) (hM : M = {x₀}) :
    sys.IsUniformlyRobustlyStable M ↔ sys.IsRobustlyStable M := by
  subst hM
  exact sys.isUniformlyRobustlyStable_singleton_iff_isRobustlyStable x₀

/-- Sufficient condition (b) for equivalence of robust and uniform robust set stability: the
destination set `M` is robustly invariant. -/
theorem SwitchedLDS.isUniformlyRobustlyStable_iff_isRobustlyStable_invariant {n m : ℕ}
    (sys : SwitchedLDS n m) (M : Set (LogicState n)) (hM : sys.IsRobustlyInvariant M) :
    sys.IsUniformlyRobustlyStable M ↔ sys.IsRobustlyStable M :=
  sys.isUniformlyRobustlyStable_iff_isRobustlyStable_of_isRobustlyInvariant M hM

/-- Sufficient condition (c) for equivalence of robust and uniform robust set stability: the
system is uncertainty-free (`Subsingleton (Fin m)`). -/
theorem SwitchedLDS.isUniformlyRobustlyStable_iff_isRobustlyStable_subsingleton {n m : ℕ}
    (sys : SwitchedLDS n m) [Subsingleton (Fin m)] (M : Set (LogicState n)) :
    sys.IsUniformlyRobustlyStable M ↔ sys.IsRobustlyStable M :=
  sys.isUniformlyRobustlyStable_iff_isRobustlyStable_of_subsingleton M

/-- For `0 < m`, robust `M`-stability implies asymptotical `M`-stability with ratio one. -/
theorem SwitchedLDS.IsRobustlyStable.isAsymptoticallyStableRatioOne {n m : ℕ}
    {sys : SwitchedLDS n m} {M : Set (LogicState n)}
    (hm : 0 < m) (hRS : sys.IsRobustlyStable M) :
    sys.IsAsymptoticallyStableRatioOne M := by
  classical
  let p₀ : PosPDV m := @PDV.uniform m ⟨hm.ne'⟩
  rw [sys.isAsymptoticallyStableRatioOne_iff_uniform_pls hm M,
    sys.pls_isAsymptoticallyStableInDist_iff_forall_exists_path_lris hm p₀ M]
  intro x₀
  let S : Set (LogicState n) :=
    {w | (x₀ = w ∨ sys.IsReachable x₀ w) ∧ ∀ z, (w = z ∨ sys.IsReachable w z) → z ∈ M}
  have hS_ne : S.Nonempty := by
    by_contra hno
    rw [Set.not_nonempty_iff_eq_empty] at hno
    have hstep : ∀ w : LogicState n, (x₀ = w ∨ sys.IsReachable x₀ w) →
        ∃ z : LogicState n, (w = z ∨ sys.IsReachable w z) ∧ z ∈ Mᶜ := by
      intro w hw
      have hwS : w ∉ S := by
        rw [hno]
        exact Set.notMem_empty w
      simp only [S, Set.mem_ofPred_eq, hw, true_and, not_forall] at hwS
      obtain ⟨z, hzw, hzM⟩ := hwS
      exact ⟨z, hzw, hzM⟩
    let j₀ : Fin m := ⟨0, hm⟩
    let StateRec := {z : LogicState n // (x₀ = z ∨ sys.IsReachable x₀ z) ∧ z ∈ Mᶜ}
    have hnext : ∀ p : StateRec,
        ∃ q : StateRec, sys.IsReachable p.1 q.1 := by
      rintro ⟨z, hz_reach, _⟩
      let w : LogicState n := sys.step j₀ z
      have hzw : sys.IsReachable z w := ⟨1, zero_lt_one, ⟨fun _ ↦ j₀, rfl⟩⟩
      have hx₀w : x₀ = w ∨ sys.IsReachable x₀ w := by
        rcases hz_reach with rfl | hrz
        · exact Or.inr hzw
        · exact Or.inr (hrz.trans hm hzw)
      obtain ⟨z', hwz', hz'Mc⟩ := hstep w hx₀w
      have hzz' : sys.IsReachable z z' := by
        rcases hwz' with rfl | hrz'
        · exact hzw
        · exact hzw.trans hm hrz'
      have hx₀z' : x₀ = z' ∨ sys.IsReachable x₀ z' := by
        rcases hz_reach with rfl | hrz
        · exact Or.inr hzz'
        · exact Or.inr (hrz.trans hm hzz')
      exact ⟨⟨z', hx₀z', hz'Mc⟩, hzz'⟩
    have hz₀_ex := hstep x₀ (Or.inl rfl)
    let z₀ : StateRec := ⟨hz₀_ex.choose, hz₀_ex.choose_spec⟩
    let seq : ℕ → StateRec := Nat.rec z₀ (fun _ p ↦ (hnext p).choose)
    have hchain : ∀ k : ℕ, sys.IsReachable (seq k).1 (seq (k + 1)).1 :=
      fun k ↦ (hnext (seq k)).choose_spec
    have hchain_add : ∀ a d : ℕ, sys.IsReachable (seq a).1 (seq (a + d + 1)).1 := by
      intro a d
      induction d with
      | zero => exact hchain a
      | succ d ih =>
          rw [show a + (d + 1) + 1 = a + d + 1 + 1 by omega]
          exact ih.trans hm (hchain (a + d + 1))
    let f : Fin (n + 1) → LogicState n := fun i ↦ (seq i.1).1
    have hcard : Fintype.card (LogicState n) < Fintype.card (Fin (n + 1)) := by
      simp only [card_logicState, Fintype.card_fin]
      omega
    obtain ⟨i₁, i₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have hab : ∃ a b : ℕ, a < b ∧ (seq a).1 = (seq b).1 := by
      rcases Nat.lt_trichotomy i₁.1 i₂.1 with hlt | heqVal | hgt
      · exact ⟨i₁.1, i₂.1, hlt, heq⟩
      · exact False.elim (hne (Fin.ext heqVal))
      · exact ⟨i₂.1, i₁.1, hgt, heq.symm⟩
    obtain ⟨a, b, hab_lt, hseq_eq⟩ := hab
    have hsplit : b = a + (b - a - 1) + 1 := by omega
    have hself : sys.IsSelfReachable (seq a).1 := by
      rw [sys.isSelfReachable_def]
      have hr := hchain_add a (b - a - 1)
      rwa [← hsplit, ← hseq_eq] at hr
    exact (sys.isRobustlyStable_iff_forall_not_isSelfReachable M).mp hRS
      (seq a).1 (seq a).2.2 hself
  obtain ⟨w, hw_reach, hw_all⟩ := hS_ne
  have hw_lris : w ∈ sys.lris M :=
    (sys.mem_lris_iff hm M w).mpr ⟨hw_all w (Or.inl rfl), fun z hz ↦ hw_all z (Or.inr hz)⟩
  rcases hw_reach with rfl | hreach
  · let j₀ : Fin m := ⟨0, hm⟩
    let y : LogicState n := sys.step j₀ x₀
    have hy_lris : y ∈ sys.lris M :=
      (sys.isRobustlyInvariant_iff_forall_step (sys.lris M)).mp
        (sys.isRobustlyInvariant_lris M) x₀ hw_lris j₀
    have hy_path : sys.stgHasPath x₀ y :=
      (sys.stgHasPath_iff_isReachable hm x₀ y).mpr ⟨1, zero_lt_one, ⟨fun _ ↦ j₀, rfl⟩⟩
    exact ⟨y, hy_lris, hy_path⟩
  · exact ⟨w, hw_lris, (sys.stgHasPath_iff_isReachable hm x₀ w).mpr hreach⟩

end StabilityRelations

end Papers.arxiv_2210_01015
