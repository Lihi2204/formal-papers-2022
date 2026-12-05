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

public import Papers.arxiv_2210_01015.SwitchedLDS

/-!
# Robust Set Stability and Uniform Robust Set Stability Criteria

This module formalizes Section 4 and Section 5.1
(`\label{SectionUniformRobustStability}`, Reachability-based Results) of Yuqian Guo and Zhitao Li,
"Robust Set Stability of Logic Dynamical Systems with respect to Uncertain Switching"
(`arXiv:2210.01015v1`):

- **Robust set stability criteria (Section 4)**:
  - `SwitchedLDS.isRobustlyStable_iff_forall_not_isSelfReachable` and
    `SwitchedLDS.isRobustlyStable_iff_selfReachableSet_subset`: robust
    $\mathcal M$-stability iff all states in $\mathcal M^c$ are self-unreachable ($\mathcal C_0
    \subseteq \mathcal M$).
  - `SwitchedLDS.isRobustlyStable_iff_reachMat_diag_eq_zero`: robust
    $\mathcal M$-stability iff $[\mathbf R]_{i,i} = 0$ for all $i \in \mathrm{Idx}(\mathcal M^c)$.
  - `SwitchedLDS.isRobustlyStable_iff_loops_subset`: robust
    $\mathcal M$-stability iff every loop vertex of the STG belongs to $\mathcal M$.
  - `SwitchedLDS.isRobustlyStable_singleton_tfae` and
    `SwitchedLDS.isRobustlyStable_singleton_iff`: three-way equivalence for
    singleton target sets $\{\boldsymbol\delta_n^j\}$ when $m > 0$.
- **Uniform robust set stability criteria (Section 5.1)**:
  - `SwitchedLDS.isUniformlyRobustlyStable_iff_forall_not_isReachable`:
    uniform robust $\mathcal M$-stability iff every state in $\mathcal M^c$ is unreachable from
    every self-reachable state.
  - `SwitchedLDS.isUniformlyRobustlyStable_iff_reachMat_eq_zero` (`\label{Theorem3}`, repaired
    condition): uniform robust $\mathcal M$-stability iff $[\mathbf R]_{i,j} = 0$ whenever
    $\boldsymbol\delta_n^i \in \mathcal M^c$ and $[\mathbf R]_{j,j} > 0$.
  - `SwitchedLDS.isUniformlyRobustlyStable_iff_stgHasPath`: uniform robust
    $\mathcal M$-stability iff no loop vertex in the STG has a directed path to $\mathcal M^c$.
  - `SwitchedLDS.isUniformlyRobustlyStable_singleton_iff_isRobustlyStable`:
    equivalence of uniform robust stability and robust stability for singleton target sets.

## Source correspondence

- `ForArXiv.tex` (`arXiv:2210.01015v1`, Sections 4 & 5.1):
  - `\label{Proposition1}`: `SwitchedLDS.traj_injOn_compl_of_forall_not_isSelfReachable`,
    `SwitchedLDS.exists_entryTime_bound_of_forall_not_isSelfReachable`,
    `SwitchedLDS.isRobustlyStable_iff_forall_not_isSelfReachable`,
    `SwitchedLDS.isRobustlyStable_iff_selfReachableSet_subset`.
  - `\label{Theorem1}`: `SwitchedLDS.isRobustlyStable_iff_reachMat_diag_eq_zero`.
  - `\label{Theorem2}`: `SwitchedLDS.isRobustlyStable_iff_loops_subset`.
  - `\label{Corollary2}`: `SwitchedLDS.isRobustlyStable_singleton_tfae`,
    `SwitchedLDS.isRobustlyStable_singleton_iff`.
  - `\label{Proposition3}`: `SwitchedLDS.isUniformlyRobustlyStable_iff_forall_not_isReachable`.
  - `\label{Theorem3}`: `SwitchedLDS.isUniformlyRobustlyStable_iff_reachMat_eq_zero`.
  - `\label{Theorem4}`: `SwitchedLDS.isUniformlyRobustlyStable_iff_stgHasPath`.
  - `\label{Corollary1}`:
    `SwitchedLDS.isUniformlyRobustlyStable_singleton_iff_isRobustlyStable`.

## Formalization Notes

In `\label{Theorem3}`, the source defines $\mathrm{Idx}(\mathcal C_0) = \{s \in [1:n] \mid
[\mathbf R]_{s,s} = 1\}$, which omits self-reachable states whose diagonal reachability entry
$[\mathbf R]_{s,s} = \sum_{k=1}^n [\boldsymbol\Gamma^k]_{s,s}$ differs from $1$ (such as
$[\mathbf R]_{s,s} > 1$ or $0 < [\mathbf R]_{s,s} < 1$);
`SwitchedLDS.isUniformlyRobustlyStable_iff_reachMat_eq_zero` uses the repaired condition
$0 < [\mathbf R]_{j,j}$.
-/

@[expose] public section

open scoped BigOperators Matrix
open TauCeti

namespace Papers.arxiv_2210_01015

/-! ### 1. Auxiliary Reachability, Matrix, and Periodic Trajectory Lemmas -/

section Helpers

private theorem SwitchedLDS.gammaMat_eq_zero_of_m_eq_zero {n : ℕ}
    (sys : SwitchedLDS n 0) :
    sys.gammaMat = 0 := by
  ext i j
  rw [sys.gammaMat_apply, sys.sumMat_apply]
  simp

private theorem SwitchedLDS.reachMat_eq_zero_of_m_eq_zero {n : ℕ}
    (sys : SwitchedLDS n 0) :
    sys.reachMat = 0 := by
  ext i j
  rw [sys.reachMat_apply, sys.gammaMat_eq_zero_of_m_eq_zero]
  simp [zero_pow (Nat.succ_ne_zero _)]

private theorem SwitchedLDS.not_isReachable_of_m_eq_zero {n : ℕ}
    (sys : SwitchedLDS n 0) (x y : LogicState n) :
    ¬ sys.IsReachable x y := by
  rw [sys.isReachable_def]
  rintro ⟨k, hk⟩
  rw [sys.isKStepReachable_def] at hk
  exact (hk.2.choose ⟨0, hk.1⟩).elim0

private theorem SwitchedLDS.not_stgHasPath_of_m_eq_zero {n : ℕ}
    (sys : SwitchedLDS n 0) (x y : LogicState n) :
    ¬ sys.stgHasPath x y := by
  rw [sys.stgHasPath_def]
  intro h
  cases h with
  | single hxy =>
      rw [sys.stg_adj_iff_gammaMat_pos, sys.gammaMat_eq_zero_of_m_eq_zero] at hxy
      simp at hxy
  | tail _ hzy =>
      rw [sys.stg_adj_iff_gammaMat_pos, sys.gammaMat_eq_zero_of_m_eq_zero] at hzy
      simp at hzy

private theorem SwitchedLDS.stgHasPath_iff_isReachable_of_all {n m : ℕ}
    (sys : SwitchedLDS n m) (x y : LogicState n) :
    sys.stgHasPath x y ↔ sys.IsReachable x y := by
  rcases m with _ | m
  · exact ⟨fun h ↦ False.elim (sys.not_stgHasPath_of_m_eq_zero x y h),
      fun h ↦ False.elim (sys.not_isReachable_of_m_eq_zero x y h)⟩
  · exact sys.stgHasPath_iff_isReachable (Nat.succ_pos m) x y

private theorem SwitchedLDS.traj_mul_periodic {n m k : ℕ} (sys : SwitchedLDS n m)
    (hk : 0 < k) (σ : Fin k → Fin m) (x₀ : LogicState n)
    (hx : sys.trajPrefix k σ x₀ = x₀) (s : ℕ) :
    sys.traj (s * k) x₀ (fun t ↦ σ ⟨t % k, Nat.mod_lt t hk⟩) = x₀ := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [Nat.succ_mul, sys.traj_add, ih]
      have hcongr :
          sys.traj k x₀ (fun r ↦ σ ⟨(s * k + r) % k, Nat.mod_lt (s * k + r) hk⟩) =
            sys.traj k x₀ (fun r ↦ σ ⟨r % k, Nat.mod_lt r hk⟩) := by
        refine sys.traj_congr (fun r _ ↦ ?_) x₀
        congr 1
        ext
        simp [Nat.add_mod]
      rw [hcongr, sys.traj_eq_trajPrefix]
      have hpref : (fun r : Fin k ↦ σ ⟨r.1 % k, Nat.mod_lt r.1 hk⟩) = σ := by
        funext r
        exact congrArg σ (Fin.ext (Nat.mod_eq_of_lt r.isLt))
      rw [hpref, hx]

private theorem SwitchedLDS.exists_isSelfReachable_reachable_from {n m : ℕ}
    (sys : SwitchedLDS n m) (hm : 0 < m) (x : LogicState n) :
    ∃ z : LogicState n, sys.IsSelfReachable z ∧ sys.IsReachable x z := by
  let σ : ℕ → Fin m := fun _ ↦ ⟨0, hm⟩
  obtain ⟨a, b, hab, _, heq⟩ := sys.exists_repeat_of_le x σ (Nat.le_succ n)
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · refine ⟨x, ⟨b, hab, ⟨fun s : Fin b ↦ σ s.1, ?_⟩⟩,
      ⟨b, hab, ⟨fun s : Fin b ↦ σ s.1, ?_⟩⟩⟩
    · rw [← sys.traj_eq_trajPrefix]
      exact heq.symm
    · rw [← sys.traj_eq_trajPrefix]
      exact heq.symm
  · refine ⟨sys.traj a x σ,
      ⟨b - a, Nat.sub_pos_of_lt hab, ⟨fun s : Fin (b - a) ↦ σ (a + s.1), ?_⟩⟩,
      ⟨a, ha, ⟨fun s : Fin a ↦ σ s.1, ?_⟩⟩⟩
    · rw [← sys.traj_eq_trajPrefix (b - a) (sys.traj a x σ) (fun t ↦ σ (a + t))]
      have hsplit : b = a + (b - a) := by omega
      conv_rhs => rw [heq, hsplit, sys.traj_add]
    · rw [← sys.traj_eq_trajPrefix]

end Helpers

/-! ### 2. Robust Set Stability Criteria (Section 4) -/

section RobustSetStability

/-- If every state in `Mᶜ` is self-unreachable, then no trajectory visits any state in `Mᶜ`
more than once (injectivity of visit times on `{t | sys.traj t x₀ σ ∈ Mᶜ}`). -/
theorem SwitchedLDS.traj_injOn_compl_of_forall_not_isSelfReachable {n m : ℕ}
    (sys : SwitchedLDS n m) (M : Set (LogicState n))
    (hM : ∀ x ∈ Mᶜ, ¬ sys.IsSelfReachable x)
    (x₀ : LogicState n) (σ : ℕ → Fin m) :
    Set.InjOn (fun t : ℕ ↦ sys.traj t x₀ σ) {t : ℕ | sys.traj t x₀ σ ∈ Mᶜ} := by
  intro t₁ ht₁ t₂ ht₂ heq
  wlog hlt : t₁ < t₂ generalizing t₁ t₂
  · rcases Nat.lt_trichotomy t₁ t₂ with h | rfl | h
    · exact False.elim (hlt h)
    · rfl
    · exact (this ht₂ ht₁ heq.symm h).symm
  change sys.traj t₁ x₀ σ = sys.traj t₂ x₀ σ at heq
  have hsub : 0 < t₂ - t₁ := Nat.sub_pos_of_lt hlt
  have hsplit : t₂ = t₁ + (t₂ - t₁) := by omega
  have hself : sys.IsSelfReachable (sys.traj t₁ x₀ σ) := by
    refine ⟨t₂ - t₁, hsub, ⟨fun s : Fin (t₂ - t₁) ↦ σ (t₁ + s.1), ?_⟩⟩
    rw [← sys.traj_eq_trajPrefix (t₂ - t₁) (sys.traj t₁ x₀ σ) (fun u ↦ σ (t₁ + u))]
    conv_rhs => rw [heq, hsplit, sys.traj_add]
  exact False.elim (hM (sys.traj t₁ x₀ σ) ht₁ hself)

/-- If every state in `Mᶜ` is self-unreachable, then the finite maximum of first-entry times over
all visited states in `Mᶜ` (or `0` when no state in `Mᶜ` is visited) bounds all visit times to
`Mᶜ`. -/
theorem SwitchedLDS.exists_entryTime_bound_of_forall_not_isSelfReachable {n m : ℕ}
    (sys : SwitchedLDS n m) (M : Set (LogicState n))
    (hM : ∀ x ∈ Mᶜ, ¬ sys.IsSelfReachable x)
    (x₀ : LogicState n) (σ : ℕ → Fin m) :
    ∃ T : ℕ, ∀ t : ℕ, sys.traj t x₀ σ ∈ Mᶜ → t ≤ T := by
  classical
  have hinj := sys.traj_injOn_compl_of_forall_not_isSelfReachable M hM x₀ σ
  let V : Finset (LogicState n) :=
    Finset.univ.filter fun x ↦ x ∈ Mᶜ ∧ ∃ t : ℕ, sys.traj t x₀ σ = x
  let entryTime : LogicState n → ℕ := fun x ↦
    if h : ∃ t : ℕ, sys.traj t x₀ σ = x then Nat.find h else 0
  refine ⟨V.sup entryTime, fun t ht ↦ ?_⟩
  set x := sys.traj t x₀ σ
  have hxV : x ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ x, ht, ⟨t, rfl⟩⟩
  have hex : ∃ s : ℕ, sys.traj s x₀ σ = x := ⟨t, rfl⟩
  have hspec : sys.traj (Nat.find hex) x₀ σ = x := Nat.find_spec hex
  have hfind_mem : sys.traj (Nat.find hex) x₀ σ ∈ Mᶜ := hspec.symm ▸ ht
  have hteq : t = Nat.find hex := hinj ht hfind_mem hspec.symm
  have hentry : entryTime x = Nat.find hex := by
    simp only [entryTime]
    split_ifs
    rfl
  rw [hteq, ← hentry]
  exact Finset.le_sup hxV

/-- `sys` is robustly `M`-stable iff every state in `Mᶜ` is self-unreachable. -/
theorem SwitchedLDS.isRobustlyStable_iff_forall_not_isSelfReachable {n m : ℕ}
    (sys : SwitchedLDS n m) (M : Set (LogicState n)) :
    sys.IsRobustlyStable M ↔ ∀ x ∈ Mᶜ, ¬ sys.IsSelfReachable x := by
  rw [sys.isRobustlyStable_def]
  constructor
  · intro hRS x hx hself
    rw [sys.isSelfReachable_def, sys.isReachable_def] at hself
    obtain ⟨k, hk⟩ := hself
    rw [sys.isKStepReachable_def] at hk
    obtain ⟨hkpos, σ, hσ⟩ := hk
    let σbar : ℕ → Fin m := fun t ↦ σ ⟨t % k, Nat.mod_lt t hkpos⟩
    obtain ⟨T, _, hM⟩ := hRS x σbar
    have hstep : T < (T + 1) * k := by
      have h1 : 1 ≤ k := hkpos
      nlinarith
    have hmem : sys.traj ((T + 1) * k) x σbar ∈ M := hM ((T + 1) * k) hstep
    rw [sys.traj_mul_periodic hkpos σ x hσ (T + 1)] at hmem
    exact hx hmem
  · intro hM x₀ σ
    obtain ⟨T₀, hbound⟩ := sys.exists_entryTime_bound_of_forall_not_isSelfReachable M hM x₀ σ
    refine ⟨T₀ + 1, Nat.succ_pos T₀, fun t ht ↦ ?_⟩
    by_contra hnot
    have hle : t ≤ T₀ := hbound t hnot
    omega

/-- `sys` is robustly `M`-stable iff the set `\mathcal C_0` of self-reachable states is contained
in `M`. -/
theorem SwitchedLDS.isRobustlyStable_iff_selfReachableSet_subset {n m : ℕ}
    (sys : SwitchedLDS n m) (M : Set (LogicState n)) :
    sys.IsRobustlyStable M ↔ sys.selfReachableSet ⊆ M := by
  rw [sys.isRobustlyStable_iff_forall_not_isSelfReachable]
  constructor
  · intro h x hx
    rw [sys.mem_selfReachableSet_iff] at hx
    by_contra hnot
    exact h x hnot hx
  · intro h x hx hself
    rw [← sys.mem_selfReachableSet_iff] at hself
    exact hx (h hself)

/-- Matrix criterion for robust `M`-stability: `sys` is robustly `M`-stable iff
`[\mathbf R]_{i,i} = 0` for every index `i` with `\boldsymbol\delta_n^i \in Mᶜ`. -/
theorem SwitchedLDS.isRobustlyStable_iff_reachMat_diag_eq_zero {n m : ℕ}
    (sys : SwitchedLDS n m) (M : Set (LogicState n)) :
    sys.IsRobustlyStable M ↔ ∀ i : Fin n, deltaState n i ∈ Mᶜ → sys.reachMat i i = 0 := by
  rw [sys.isRobustlyStable_iff_forall_not_isSelfReachable]
  rcases m with _ | m
  · constructor
    · intro _ i _
      rw [sys.reachMat_eq_zero_of_m_eq_zero]
      rfl
    · intro _ x _
      rw [sys.isSelfReachable_def]
      exact sys.not_isReachable_of_m_eq_zero x x
  · have hm : 0 < m + 1 := Nat.succ_pos m
    constructor
    · intro h i hi
      have hnot : ¬ sys.IsSelfReachable (deltaState n i) := h (deltaState n i) hi
      rw [sys.isSelfReachable_iff_reachMat_diag_pos hm, idx_deltaState] at hnot
      exact le_antisymm (not_lt.mp hnot) (sys.reachMat_nonneg i i)
    · intro h x hx hself
      rw [sys.isSelfReachable_iff_reachMat_diag_pos hm] at hself
      have hx' : deltaState n (idx x) ∈ Mᶜ := by simpa only [deltaState_idx] using hx
      have hzero : sys.reachMat (idx x) (idx x) = 0 := h (idx x) hx'
      linarith

/-- STG loop criterion for robust `M`-stability: `sys` is robustly `M`-stable iff every vertex
lying on a directed loop in `sys.stg` belongs to `M`. -/
theorem SwitchedLDS.isRobustlyStable_iff_loops_subset {n m : ℕ}
    (sys : SwitchedLDS n m) (M : Set (LogicState n)) :
    sys.IsRobustlyStable M ↔ ∀ x : LogicState n, sys.stgHasPath x x → x ∈ M := by
  rw [sys.isRobustlyStable_iff_forall_not_isSelfReachable]
  constructor
  · intro h x hloop
    rw [sys.stgHasPath_iff_isReachable_of_all] at hloop
    by_contra hnot
    exact h x hnot hloop
  · intro h x hx hself
    rw [sys.isSelfReachable_def, ← sys.stgHasPath_iff_isReachable_of_all] at hself
    exact hx (h x hself)

/-- Three-way equivalence (`List.TFAE`) for robust stability with respect to a singleton
`{\boldsymbol\delta_n^j}` when `0 < m`: robust stability, vanishing of all off-target diagonal
entries of `\mathbf R`, and `\boldsymbol\delta_n^j` being the unique self-reachable state. -/
theorem SwitchedLDS.isRobustlyStable_singleton_tfae {n m : ℕ} (sys : SwitchedLDS n m)
    (hm : 0 < m) (j : Fin n) :
    List.TFAE
      [ sys.IsRobustlyStable {deltaState n j},
        ∀ i : Fin n, i ≠ j → sys.reachMat i i = 0,
        sys.IsSelfReachable (deltaState n j) ∧
          ∀ x : LogicState n, sys.IsSelfReachable x → x = deltaState n j ] := by
  tfae_have 1 → 2 := by
    intro hRS i hij
    rw [sys.isRobustlyStable_iff_reachMat_diag_eq_zero] at hRS
    apply hRS
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact (deltaState_injective n).ne hij
  tfae_have 2 → 3 := by
    intro hdiag
    have huniq : ∀ x : LogicState n, sys.IsSelfReachable x → x = deltaState n j := by
      intro x hx
      rw [sys.isSelfReachable_iff_reachMat_diag_pos hm] at hx
      by_contra hne
      have hine : idx x ≠ j := fun h ↦ hne (by rw [← deltaState_idx x, h])
      have hzero := hdiag (idx x) hine
      linarith
    obtain ⟨z, hz, _⟩ := sys.exists_isSelfReachable_reachable_from hm (deltaState n j)
    have hzj : z = deltaState n j := huniq z hz
    exact ⟨hzj ▸ hz, huniq⟩
  tfae_have 3 → 1 := by
    rintro ⟨_, huniq⟩
    rw [sys.isRobustlyStable_iff_forall_not_isSelfReachable]
    intro x hx hself
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
    exact hx (huniq x hself)
  tfae_finish

/-- For `0 < m`, `sys` is robustly `{\boldsymbol\delta_n^j}`-stable iff
`\boldsymbol\delta_n^j` is the unique self-reachable state of `sys`. -/
theorem SwitchedLDS.isRobustlyStable_singleton_iff {n m : ℕ} (sys : SwitchedLDS n m)
    (hm : 0 < m) (j : Fin n) :
    sys.IsRobustlyStable {deltaState n j} ↔
      sys.IsSelfReachable (deltaState n j) ∧
        ∀ x : LogicState n, sys.IsSelfReachable x → x = deltaState n j :=
  (sys.isRobustlyStable_singleton_tfae hm j).out 1 3

end RobustSetStability

/-! ### 3. Uniform Robust Set Stability Criteria (Section 5.1) -/

section UniformRobustSetStability

/-- `sys` is uniformly robustly `M`-stable iff every state in `Mᶜ` is unreachable from every
self-reachable state. -/
theorem SwitchedLDS.isUniformlyRobustlyStable_iff_forall_not_isReachable {n m : ℕ}
    (sys : SwitchedLDS n m) (M : Set (LogicState n)) :
    sys.IsUniformlyRobustlyStable M ↔
      ∀ x₀ : LogicState n, sys.IsSelfReachable x₀ → ∀ x₁ ∈ Mᶜ, ¬ sys.IsReachable x₀ x₁ := by
  rw [sys.isUniformlyRobustlyStable_def]
  constructor
  · rintro ⟨T, _, hunif⟩ x₀ hself x₁ hx₁ hreach
    rw [sys.isSelfReachable_def, sys.isReachable_def] at hself
    obtain ⟨kbar, hkbar⟩ := hself
    rw [sys.isKStepReachable_def] at hkbar
    obtain ⟨hkbar_pos, σbar, hσbar⟩ := hkbar
    rw [sys.isReachable_def] at hreach
    obtain ⟨k₁, hk₁⟩ := hreach
    rw [sys.isKStepReachable_def] at hk₁
    obtain ⟨hk₁_pos, σ, hσ⟩ := hk₁
    let j : ℕ := T + 1
    let τ : ℕ → Fin m := fun t ↦
      if _ : t < j * kbar then σbar ⟨t % kbar, Nat.mod_lt t hkbar_pos⟩
      else if h2 : t - j * kbar < k₁ then σ ⟨t - j * kbar, h2⟩
      else σ ⟨0, hk₁_pos⟩
    have hpart1 : sys.traj (j * kbar) x₀ τ = x₀ := by
      have hcongr :
          sys.traj (j * kbar) x₀ τ =
            sys.traj (j * kbar) x₀ (fun t ↦ σbar ⟨t % kbar, Nat.mod_lt t hkbar_pos⟩) := by
        refine sys.traj_congr (fun s hs ↦ ?_) x₀
        simp only [τ]
        split_ifs
        rfl
      rw [hcongr, sys.traj_mul_periodic hkbar_pos σbar x₀ hσbar j]
    have htraj : sys.traj (j * kbar + k₁) x₀ τ = x₁ := by
      rw [sys.traj_add, hpart1]
      have hcongr :
          sys.traj k₁ x₀ (fun s ↦ τ (j * kbar + s)) =
            sys.traj k₁ x₀ (fun s ↦ if h : s < k₁ then σ ⟨s, h⟩ else σ ⟨0, hk₁_pos⟩) := by
        refine sys.traj_congr (fun s hs ↦ ?_) x₀
        simp only [τ]
        split_ifs with h1 h2
        · omega
        · exact congrArg σ (Fin.ext (Nat.add_sub_cancel_left (j * kbar) s))
        · exact False.elim (h2 ((Nat.add_sub_cancel_left (j * kbar) s).symm ▸ hs))
      rw [hcongr, sys.traj_eq_trajPrefix]
      have hpref :
          (fun s : Fin k₁ ↦ if h : s.1 < k₁ then σ ⟨s.1, h⟩ else σ ⟨0, hk₁_pos⟩) = σ := by
        ext s
        split_ifs with hs
        · rfl
        · exact False.elim (hs s.isLt)
      rw [hpref, hσ]
    have hgt : T < j * kbar + k₁ := by
      have hj : T + 1 ≤ j * kbar := by
        simpa [j] using Nat.le_mul_of_pos_right (T + 1) hkbar_pos
      omega
    exact hx₁ (htraj ▸ hunif x₀ τ (j * kbar + k₁) hgt)
  · intro h
    refine ⟨n + 1, Nat.succ_pos n, fun x₀ σ t ht ↦ ?_⟩
    by_contra hnot
    obtain ⟨z, hz, hreach⟩ := sys.exists_selfReachable_of_lt x₀ σ (by omega : n < t)
    exact h z hz (sys.traj t x₀ σ) hnot hreach

/-- Matrix criterion for uniform robust `M`-stability (with the repaired condition
`0 < [\mathbf R]_{j,j}` characterizing self-reachable states `\mathcal C_0` in place of
`[\mathbf R]_{s,s} = 1`): `sys` is uniformly robustly `M`-stable iff `[\mathbf R]_{i,j} = 0` for
all `i` with `\boldsymbol\delta_n^i \in Mᶜ` and all `j` with `0 < [\mathbf R]_{j,j}`. -/
theorem SwitchedLDS.isUniformlyRobustlyStable_iff_reachMat_eq_zero {n m : ℕ}
    (sys : SwitchedLDS n m) (M : Set (LogicState n)) :
    sys.IsUniformlyRobustlyStable M ↔
      ∀ i j : Fin n, deltaState n i ∈ Mᶜ → 0 < sys.reachMat j j → sys.reachMat i j = 0 := by
  rw [sys.isUniformlyRobustlyStable_iff_forall_not_isReachable]
  rcases m with _ | m
  · constructor
    · intro _ i j _ _
      rw [sys.reachMat_eq_zero_of_m_eq_zero]
      rfl
    · intro _ x₀ hself
      rw [sys.isSelfReachable_def] at hself
      exact False.elim (sys.not_isReachable_of_m_eq_zero x₀ x₀ hself)
  · have hm : 0 < m + 1 := Nat.succ_pos m
    constructor
    · intro h i j hi hj
      have hj' : sys.IsSelfReachable (deltaState n j) :=
        (sys.isSelfReachable_iff_reachMat_diag_pos hm (deltaState n j)).mpr
          (by simpa only [idx_deltaState] using hj)
      have hnot := h (deltaState n j) hj' (deltaState n i) hi
      rw [sys.isReachable_iff_reachMat_pos hm i j] at hnot
      exact le_antisymm (not_lt.mp hnot) (sys.reachMat_nonneg i j)
    · intro h x₀ hself x₁ hx₁ hreach
      rw [sys.isSelfReachable_iff_reachMat_diag_pos hm] at hself
      rw [sys.isReachable_iff_reachMat_idx_pos hm] at hreach
      have hx₁' : deltaState n (idx x₁) ∈ Mᶜ := by simpa only [deltaState_idx] using hx₁
      have hzero := h (idx x₁) (idx x₀) hx₁' hself
      linarith

/-- STG path criterion for uniform robust `M`-stability: `sys` is uniformly robustly `M`-stable
iff no vertex lying on a directed loop in `sys.stg` has a directed path to any state in `Mᶜ`. -/
theorem SwitchedLDS.isUniformlyRobustlyStable_iff_stgHasPath {n m : ℕ}
    (sys : SwitchedLDS n m) (M : Set (LogicState n)) :
    sys.IsUniformlyRobustlyStable M ↔
      ∀ x₀ : LogicState n, sys.stgHasPath x₀ x₀ → ∀ x₁ ∈ Mᶜ, ¬ sys.stgHasPath x₀ x₁ := by
  rw [sys.isUniformlyRobustlyStable_iff_forall_not_isReachable]
  simp_rw [sys.stgHasPath_iff_isReachable_of_all, sys.isSelfReachable_def]

/-- For any singleton target set `{x₀}`, uniform robust `{x₀}`-stability is equivalent to robust
`{x₀}`-stability. -/
theorem SwitchedLDS.isUniformlyRobustlyStable_singleton_iff_isRobustlyStable {n m : ℕ}
    (sys : SwitchedLDS n m) (x₀ : LogicState n) :
    sys.IsUniformlyRobustlyStable {x₀} ↔ sys.IsRobustlyStable {x₀} := by
  refine ⟨fun h ↦ h.isRobustlyStable, fun hRS ↦ ?_⟩
  rcases m with _ | m
  · rw [sys.isUniformlyRobustlyStable_def]
    refine ⟨1, Nat.one_pos, fun _ σ _ _ ↦ (σ 0).elim0⟩
  · have hm : 0 < m + 1 := Nat.succ_pos m
    have hRS' : sys.IsRobustlyStable {deltaState n (idx x₀)} := by
      simpa only [deltaState_idx] using hRS
    obtain ⟨_, huniq⟩ := (sys.isRobustlyStable_singleton_iff hm (idx x₀)).mp hRS'
    simp only [deltaState_idx] at huniq
    rw [sys.isUniformlyRobustlyStable_iff_stgHasPath]
    intro y hy x₁ hx₁ hpath
    rw [sys.stgHasPath_iff_isReachable_of_all] at hy hpath
    have hyx₀ : y = x₀ := huniq y hy
    rw [hyx₀] at hpath
    obtain ⟨z, hz, hxz⟩ := sys.exists_isSelfReachable_reachable_from hm x₁
    have hzx₀ : z = x₀ := huniq z hz
    rw [hzx₀] at hxz
    have hx₁self : sys.IsSelfReachable x₁ := (sys.isSelfReachable_def x₁).mpr (hxz.trans hm hpath)
    exact hx₁ (huniq x₁ hx₁self)

end UniformRobustSetStability

end Papers.arxiv_2210_01015
