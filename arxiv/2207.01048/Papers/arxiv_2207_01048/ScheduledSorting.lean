module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Lion, Farhad Arbab, Carolyn
   Talcott, "A Formal Framework for Distributed Cyber-Physical Systems", arXiv:2207.01048,
   https://arxiv.org/abs/2207.01048. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01048.Sorting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Coordinated-Cadence Repair for 3-Robot Minimalist Sorting (Section 4.3, Table 4)

Sharp coordinated-cadence repair (`main.tex:679-681`, Table 4) for `arXiv:2207.01048`,
showing:

- `scheduledSortingSystem`: the Table 4 system where `R(1)` and `R(2)` execute consecutive
  movement steps and `R(3)` is released synchronously after `N(2)`.
- `no_single_robot_sorting_coordinator_scheduled`: even under the coordinated cadence, no
  sensor-receptive single-robot coordinator on `robotInterface 1 1` can force sorting.
- `minimalist_coordinator_conforms`: the minimalist coordinator `minimalistCoordinator` (`C₁₂`
  over `E_R(1, 1) ∪ {N(2)}`) has strictly smaller interface, belongs to
  `rightCoordinators`, and yields a nonempty composite behavior.
-/

public section

namespace Papers.arxiv_2207_01048

section ScheduledThreeRobotSorting

/-- Scheduled `R(1)` for coordinated sorting (`main.tex:634-644`): consecutive movement steps
`n₁, n₁+1, n₁+2, n₁+3` before reading at `n₅ > n₁ + 3`. -/
def table4SchedR1 : Component (CPSEvent ℕ) where
  interface := robotInterface 1 1
  behavior :=
    { σ | ∃ n₁ n₅ : ℕ, ∃ x y : ℤ,
      n₁ + 3 < n₅ ∧ -20 ≤ x ∧ x ≤ 20 ∧ -20 ≤ y ∧ y ≤ 20 ∧
      σ = table4R1Trace n₁ (n₁ + 1) (n₁ + 2) (n₁ + 3) n₅ x y }
  behavior_subset := by
    rintro _ ⟨_, _, x, y, _, hx1, hx2, hy1, hy2, rfl⟩
    exact table4R1Trace_mem_over ⟨hx1, hx2⟩ ⟨hy1, hy2⟩

/-- Scheduled `R(2)` for coordinated sorting (`main.tex:634-644`): consecutive movement steps
`m₁, m₁+1, m₁+2, m₁+3` before reading at `m₅ > m₁ + 3`. -/
def table4SchedR2 : Component (CPSEvent ℕ) where
  interface := robotInterface 2 1
  behavior :=
    { σ | ∃ m₁ m₅ : ℕ, ∃ x y : ℤ,
      m₁ + 3 < m₅ ∧ -20 ≤ x ∧ x ≤ 20 ∧ -20 ≤ y ∧ y ≤ 20 ∧
      σ = table4R2Trace m₁ (m₁ + 1) (m₁ + 2) (m₁ + 3) m₅ x y }
  behavior_subset := by
    rintro _ ⟨_, _, x, y, _, hx1, hx2, hy1, hy2, rfl⟩
    exact table4R2Trace_mem_over ⟨hx1, hx2⟩ ⟨hy1, hy2⟩

/-- Coordinated release component synchronizing `R(3)`'s two `E(3)` steps at steps `m + 1` and
`m + 2` immediately following `R(2)`'s `N(2)` at step `m`. -/
def r3ReleaseAfterN2 : Component (CPSEvent ℕ) where
  interface := {evN2, evE3}
  behavior :=
    { σ | ∃ m : ℕ,
      σ = TES.periodic
        (fun k => (if k = m then {evN2} else ∅) ∪
          (if k = m + 1 ∨ k = m + 2 then {evE3} else ∅))
        unitPeriod }
  behavior_subset := by
    rintro _ ⟨m, rfl⟩
    rw [TES.mem_over_iff]
    intro k e he
    simp only [TES.periodic_obs, Set.mem_union] at he
    rcases he with h1 | h2
    · split_ifs at h1
      · cases h1; exact Or.inl rfl
      · exact False.elim h1
    · split_ifs at h2
      · cases h2; exact Or.inr rfl
      · exact False.elim h2

@[simp]
theorem table4SchedR1_interface : table4SchedR1.interface = robotInterface 1 1 := by rfl

theorem mem_table4SchedR1_behavior_iff {σ : TES (CPSEvent ℕ)} :
    σ ∈ table4SchedR1.behavior ↔
      ∃ n₁ n₅ : ℕ, ∃ x y : ℤ,
        n₁ + 3 < n₅ ∧ -20 ≤ x ∧ x ≤ 20 ∧ -20 ≤ y ∧ y ≤ 20 ∧
        σ = table4R1Trace n₁ (n₁ + 1) (n₁ + 2) (n₁ + 3) n₅ x y :=
  Iff.rfl

@[simp]
theorem table4SchedR2_interface : table4SchedR2.interface = robotInterface 2 1 := by rfl

theorem mem_table4SchedR2_behavior_iff {σ : TES (CPSEvent ℕ)} :
    σ ∈ table4SchedR2.behavior ↔
      ∃ m₁ m₅ : ℕ, ∃ x y : ℤ,
        m₁ + 3 < m₅ ∧ -20 ≤ x ∧ x ≤ 20 ∧ -20 ≤ y ∧ y ≤ 20 ∧
        σ = table4R2Trace m₁ (m₁ + 1) (m₁ + 2) (m₁ + 3) m₅ x y :=
  Iff.rfl

@[simp]
theorem r3ReleaseAfterN2_interface : r3ReleaseAfterN2.interface = {evN2, evE3} := by rfl

theorem mem_r3ReleaseAfterN2_behavior_iff {σ : TES (CPSEvent ℕ)} :
    σ ∈ r3ReleaseAfterN2.behavior ↔
      ∃ m : ℕ,
        σ = TES.periodic
          (fun k => (if k = m then {evN2} else ∅) ∪
            (if k = m + 1 ∨ k = m + 2 then {evE3} else ∅))
          unitPeriod :=
  Iff.rfl

/-- Coordinated 3-robot network `(R_sched(1) ⋈ R_sched(2) ⋈ R(3)) ⋈ R_rel` enforcing consecutive
local moves and `R(3)` release after `N(2)`. -/
noncomputable def scheduledRobotNetwork : Component (CPSEvent ℕ) :=
  syncProd (syncProd (syncProd table4SchedR1 table4SchedR2) table4R3) r3ReleaseAfterN2

theorem scheduledRobotNetwork_def :
    scheduledRobotNetwork =
      syncProd (syncProd (syncProd table4SchedR1 table4SchedR2) table4R3) r3ReleaseAfterN2 := by
  rfl

theorem scheduledRobotNetwork_interface :
    scheduledRobotNetwork.interface =
      robotInterface 1 1 ∪ robotInterface 2 1 ∪ robotInterface 3 1 := by
  rw [scheduledRobotNetwork, syncProd_interface, syncProd_interface, syncProd_interface,
    table4SchedR1_interface, table4SchedR2_interface, table4R3_interface,
    r3ReleaseAfterN2_interface]
  have hsub : ({evN2, evE3} : Set (CPSEvent ℕ)) ⊆
      robotInterface 1 1 ∪ robotInterface 2 1 ∪ robotInterface 3 1 := by
    rintro e (rfl | rfl)
    · exact Or.inl (Or.inr evN2_mem_R2)
    · exact Or.inr evE3_mem_R3
  exact Set.union_eq_left.mpr hsub

theorem mem_scheduledRobotNetwork_behavior_iff {η : TES (CPSEvent ℕ)} :
    η ∈ scheduledRobotNetwork.behavior ↔
      η ∈ (syncProd (syncProd (syncProd table4SchedR1 table4SchedR2) table4R3)
        r3ReleaseAfterN2).behavior :=
  Iff.rfl

/-- Coordinated 3-robot sorting system `S_sched` (`main.tex:679-681`): sharp repair under which
the minimalist coordinator `C₁₂` forces conformance to `sortedComponent {1, 2, 3}`. -/
noncomputable def scheduledSortingSystem : Component (CPSEvent ℕ) :=
  Component.prod (fieldRobotSig ℕ robotVel) scheduledRobotNetwork sortingGrid

theorem scheduledSortingSystem_def :
    scheduledSortingSystem =
      Component.prod (fieldRobotSig ℕ robotVel) scheduledRobotNetwork sortingGrid := by
  rfl

theorem scheduledSortingSystem_interface :
    scheduledSortingSystem.interface = sortingSystemInterface := by
  rw [scheduledSortingSystem, fieldRobotProd_interface, scheduledRobotNetwork_interface,
    sortingGrid_interface, sortingSystemInterface_eq]

theorem mem_scheduledSortingSystem_behavior_iff {η : TES (CPSEvent ℕ)} :
    η ∈ scheduledSortingSystem.behavior ↔
      ∃ σ ∈ scheduledRobotNetwork.behavior, ∃ τ ∈ sortingGrid.behavior,
        fieldRobotRel robotVel scheduledRobotNetwork.interface sortingGrid.interface σ τ ∧
        η = σ.union τ := by
  rw [scheduledSortingSystem_def]
  exact mem_fieldRobotProd_behavior_iff

private theorem syncRel_mem_iff {E₁ E₂ : Set (CPSEvent ℕ)} {τ₁ τ₂ : TES (CPSEvent ℕ)}
    (h : syncRel E₁ E₂ τ₁ τ₂) {t : PosReal} {e : CPSEvent ℕ} (he1 : e ∈ E₁) (he2 : e ∈ E₂) :
    e ∈ τ₁.atTime t ↔ e ∈ τ₂.atTime t := by
  have ht := congrArg (e ∈ ·) ((syncRel_iff.mp h) t)
  simpa [Set.mem_inter_iff, he1, he2] using ht

private theorem union_eq_left_of_obs_subset {τ σ : TES (CPSEvent ℕ)}
    (ht : τ.time = σ.time) (hsub : ∀ k, σ.obs k ⊆ τ.obs k) : τ.union σ = τ := by
  have h := union_obs_of_time_eq ht
  apply TES.ext_dom_atTime (TES.dom_eq_of_time_eq h.1)
  intro s
  by_cases hs : s ∈ τ.dom
  · obtain ⟨k, rfl⟩ := TES.mem_dom_iff.mp hs
    have htk : (τ.union σ).time k = τ.time k := congrFun (congrArg DFunLike.coe h.1) k
    conv_lhs => rw [← htk, TES.atTime_time, h.2 k]
    rw [TES.atTime_time, Set.union_eq_left.mpr (hsub k)]
  · have hs' : s ∉ (τ.union σ).dom := by rwa [TES.dom_eq_of_time_eq h.1]
    rw [TES.atTime_of_not_mem_dom hs', TES.atTime_of_not_mem_dom hs]

private theorem evN2_not_mem_R13 {i : ℕ} (hi : i ≠ 2) : evN2 ∉ robotInterface i 1 := by
  rw [mem_robotInterface_iff]
  rintro (⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩) <;> cases h; exact hi rfl

private theorem evE3_not_mem_R12 {i : ℕ} (hi : i ≠ 3) : evE3 ∉ robotInterface i 1 := by
  rw [mem_robotInterface_iff]
  rintro (⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩) <;> cases h; exact hi rfl

private theorem schedR12_disjoint_R3 :
    Disjoint (syncProd table4SchedR1 table4SchedR2).interface table4R3.interface := by
  rw [syncProd_interface, table4SchedR1_interface, table4SchedR2_interface, table4R3_interface]
  exact Disjoint.union_left (robotInterface_disjoint (by decide))
    (robotInterface_disjoint (by decide))

private theorem scheduledRobotNetwork_mem_of_triple
    {n₁ n₅ m₁ m₅ k₃ : ℕ} {x₁ y₁ x₂ y₂ x₃ y₃ : ℤ}
    (hn : n₁ + 3 < n₅) (hm : m₁ + 3 < m₅) (hk : m₁ + 2 < k₃)
    (hx₁ : -20 ≤ x₁ ∧ x₁ ≤ 20) (hy₁ : -20 ≤ y₁ ∧ y₁ ≤ 20)
    (hx₂ : -20 ≤ x₂ ∧ x₂ ≤ 20) (hy₂ : -20 ≤ y₂ ∧ y₂ ≤ 20)
    (hx₃ : -20 ≤ x₃ ∧ x₃ ≤ 20) (hy₃ : -20 ≤ y₃ ∧ y₃ ≤ 20) :
    let τ₁ := table4R1Trace n₁ (n₁ + 1) (n₁ + 2) (n₁ + 3) n₅ x₁ y₁
    let τ₂ := table4R2Trace m₁ (m₁ + 1) (m₁ + 2) (m₁ + 3) m₅ x₂ y₂
    let τ₃ := table4R3Trace (m₁ + 1) (m₁ + 2) k₃ x₃ y₃
    ((τ₁.union τ₂).union τ₃) ∈ scheduledRobotNetwork.behavior := by
  intro τ₁ τ₂ τ₃
  have h1m : τ₁ ∈ table4SchedR1.behavior :=
    ⟨n₁, n₅, x₁, y₁, hn, hx₁.1, hx₁.2, hy₁.1, hy₁.2, rfl⟩
  have h2m : τ₂ ∈ table4SchedR2.behavior :=
    ⟨m₁, m₅, x₂, y₂, hm, hx₂.1, hx₂.2, hy₂.1, hy₂.2, rfl⟩
  have h3m : τ₃ ∈ table4R3.behavior :=
    mem_table4R3_behavior_iff.mpr
      ⟨m₁ + 1, m₁ + 2, k₃, x₃, y₃, Nat.lt_succ_self _, hk, hx₃.1, hx₃.2, hy₃.1, hy₃.2, rfl⟩
  have ht1 : τ₁.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time :=
    table4R1Trace_time _ _ _ _ _ _ _
  have ht2 : τ₂.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time :=
    table4R2Trace_time _ _ _ _ _ _ _
  have ht3 : τ₃.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time :=
    table4R3Trace_time _ _ _ _ _
  have h12 := union_obs_of_time_eq (ht1.trans ht2.symm)
  have h123 := union_obs_of_time_eq ((h12.1.trans ht1).trans ht3.symm)
  have h12_mem : τ₁.union τ₂ ∈ (syncProd table4SchedR1 table4SchedR2).behavior := by
    rw [syncProd_behavior_of_disjoint (robotInterface_disjoint (by decide))]
    exact ⟨τ₁, h1m, τ₂, h2m, rfl⟩
  have h123_mem : (τ₁.union τ₂).union τ₃ ∈
      (syncProd (syncProd table4SchedR1 table4SchedR2) table4R3).behavior := by
    rw [syncProd_behavior_of_disjoint schedR12_disjoint_R3]
    exact ⟨τ₁.union τ₂, h12_mem, τ₃, h3m, rfl⟩
  let σr : TES (CPSEvent ℕ) := TES.periodic
    (fun k => (if k = m₁ then {evN2} else ∅) ∪
      (if k = m₁ + 1 ∨ k = m₁ + 2 then {evE3} else ∅))
    unitPeriod
  have hσr_mem : σr ∈ r3ReleaseAfterN2.behavior := ⟨m₁, rfl⟩
  have htr : σr.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time := periodic_unitTime _
  have ht123 : ((τ₁.union τ₂).union τ₃).time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time :=
    (h123.1.trans h12.1).trans ht1
  have hsub : ∀ k, σr.obs k ⊆ ((τ₁.union τ₂).union τ₃).obs k := by
    intro k e he
    rw [h123.2, h12.2]
    dsimp only [σr] at he
    rw [TES.periodic_obs] at he
    rcases he with h1 | h2
    · split_ifs at h1 with hkm
      · cases h1; left; right; dsimp only [τ₂]; rw [table4R2_obs_eq]; simp [hkm]
      · exact False.elim h1
    · split_ifs at h2 with hkm
      · cases h2; right; dsimp only [τ₃]; rw [table4R3_obs_eq]
        rcases hkm with rfl | rfl <;> simp
      · exact False.elim h2
  have hI_mem : ∀ {e : CPSEvent ℕ}, e ∈ ({evN2, evE3} : Set (CPSEvent ℕ)) →
      e ∈ (syncProd (syncProd table4SchedR1 table4SchedR2) table4R3).interface := by
    intro e he
    rw [syncProd_interface, syncProd_interface]
    rcases he with rfl | rfl
    · exact Or.inl (Or.inr evN2_mem_R2)
    · rw [table4R3_interface]; exact Or.inr evE3_mem_R3
  have hrel : syncRel (syncProd (syncProd table4SchedR1 table4SchedR2) table4R3).interface
      r3ReleaseAfterN2.interface ((τ₁.union τ₂).union τ₃) σr := by
    rw [syncRel_iff]
    intro t
    by_cases ht : t ∈ σr.dom
    · obtain ⟨k, rfl⟩ := TES.mem_dom_iff.mp ht
      have htk : ((τ₁.union τ₂).union τ₃).time k = σr.time k :=
        congrFun (congrArg DFunLike.coe (ht123.trans htr.symm)) k
      conv_lhs => rw [← htk, TES.atTime_time]
      rw [TES.atTime_time]
      ext e
      simp only [Set.mem_inter_iff]
      constructor
      · rintro ⟨he, heI⟩
        change e ∈ ({evN2, evE3} : Set (CPSEvent ℕ)) at heI
        refine ⟨?_, hI_mem heI⟩
        rw [h123.2, h12.2] at he
        dsimp only [σr]
        rw [TES.periodic_obs]
        rcases heI with rfl | rfl
        · rcases he with (he1 | he2) | he3
          · exact absurd (TES.mem_over_iff.mp (table4R1Trace_mem_over hx₁ hy₁) k he1)
              (evN2_not_mem_R13 (by decide))
          · dsimp only [τ₂] at he2; rw [table4R2_obs_eq] at he2
            simp only [Set.mem_union] at he2
            rcases he2 with (((h | h) | h) | h) | h
            · split_ifs at h with hkm
              · left; simp [hkm]
              · exact False.elim h
            · split_ifs at h <;> cases h
            · split_ifs at h <;> cases h
            · split_ifs at h <;> cases h
            · split_ifs at h <;> cases h
          · exact absurd (TES.mem_over_iff.mp (table4R3Trace_mem_over hx₃ hy₃) k he3)
              (evN2_not_mem_R13 (by decide))
        · rcases he with (he1 | he2) | he3
          · exact absurd (TES.mem_over_iff.mp (table4R1Trace_mem_over hx₁ hy₁) k he1)
              (evE3_not_mem_R12 (by decide))
          · exact absurd (TES.mem_over_iff.mp (table4R2Trace_mem_over hx₂ hy₂) k he2)
              (evE3_not_mem_R12 (by decide))
          · dsimp only [τ₃] at he3; rw [table4R3_obs_eq] at he3
            simp only [Set.mem_union] at he3
            rcases he3 with (h | h) | h
            · split_ifs at h with hkm
              · right; simp [hkm]
              · exact False.elim h
            · split_ifs at h with hkm
              · right; simp [hkm]
              · exact False.elim h
            · split_ifs at h <;> cases h
      · rintro ⟨he, _⟩
        refine ⟨hsub k he, ?_⟩
        exact TES.mem_over_iff.mp (r3ReleaseAfterN2.behavior_subset hσr_mem) k he
    · have ht' : t ∉ ((τ₁.union τ₂).union τ₃).dom := by
        rwa [TES.dom_eq_of_time_eq (ht123.trans htr.symm)]
      rw [TES.atTime_of_not_mem_dom ht', TES.atTime_of_not_mem_dom ht]; simp
  rw [← union_eq_left_of_obs_subset (ht123.trans htr.symm) hsub]
  exact mem_syncProd_behavior_iff.mpr ⟨_, h123_mem, σr, hσr_mem, hrel, rfl⟩

private def schedMoveBad (n₁ n₅ : ℕ) (k i : ℕ) : Option Direction :=
  if i = 1 then
    if k = n₁ then some .north else if k = n₁ + 1 then some .west
    else if k = n₁ + 2 then some .west else if k = n₁ + 3 then some .south else none
  else if i = 2 then
    if k = n₅ + 1 then some .north else if k = n₅ + 2 then some .west
    else if k = n₅ + 3 then some .south else if k = n₅ + 4 then some .east else none
  else if i = 3 then
    if k = n₅ + 2 then some .east else if k = n₅ + 3 then some .east else none
  else none

/-- Even on the coordinated-cadence system `scheduledSortingSystem`, no single-robot-interface
sensor-receptive coordinator `C` on `robotInterface 1 1` can force conformance to
`sortedComponent {1, 2, 3}`. -/
theorem no_single_robot_sorting_coordinator_scheduled (C : Component (CPSEvent ℕ))
    (hCE : C.interface = robotInterface 1 1)
    (hsens : SensorReceptive1 C)
    (hnonempty : (syncProd scheduledSortingSystem C).behavior.Nonempty) :
    ¬ (syncProd scheduledSortingSystem C).Refines
      (sortedComponent {1, 2, 3} sortingSystemInterface) := by
  intro href
  obtain ⟨η, hη⟩ := hnonempty
  obtain ⟨ηS, hηS, τC, hτCC, hrel, rfl⟩ := mem_syncProd_behavior_iff.mp hη
  obtain ⟨τ_net, hτ_net, σ, hσ, _, rfl⟩ := mem_fieldRobotProd_behavior_iff.mp hηS
  obtain ⟨τ₁₂₃, hτ₁₂₃, σ_rel, hσ_rel, _, rfl⟩ := mem_syncProd_behavior_iff.mp hτ_net
  rw [syncProd_behavior_of_disjoint schedR12_disjoint_R3] at hτ₁₂₃
  obtain ⟨τ₁₂, hτ₁₂, τ₃, hτ₃, rfl⟩ := hτ₁₂₃
  rw [syncProd_behavior_of_disjoint (robotInterface_disjoint (by decide))] at hτ₁₂
  obtain ⟨τ₁, hτ₁, τ₂, hτ₂, rfl⟩ := hτ₁₂
  rcases hτ₁ with ⟨n₁, n₅, x₁, y₁, hn15, hx11, hx12, hy11, hy12, rfl⟩
  rcases hτ₂ with ⟨m₁, m₅, x₂, y₂, hm15, hx21, hx22, hy21, hy22, hτ₂eq⟩
  rw [mem_table4R3_behavior_iff] at hτ₃
  rcases hτ₃ with ⟨k₁, k₂, k₃, x₃, y₃, hk12, hk23, hx31, hx32, hy31, hy32, hτ₃eq⟩
  rcases hσ_rel with ⟨m_rel, hσ_rel_eq⟩
  have hτC_eq : ∀ t : PosReal,
      τC.atTime t = (table4R1Trace n₁ (n₁ + 1) (n₁ + 2) (n₁ + 3) n₅ x₁ y₁).atTime t := by
    intro t
    have hrelt := (syncRel_iff.mp hrel) t
    have hR1sub : robotInterface 1 1 ⊆ sortingSystemInterface := by
      rw [sortingSystemInterface_eq]
      exact Set.Subset.trans Set.subset_union_left
        (Set.Subset.trans Set.subset_union_left Set.subset_union_left)
    have hτCsub : τC.atTime t ∩ scheduledSortingSystem.interface = τC.atTime t := by
      rw [scheduledSortingSystem_interface]
      exact Set.inter_eq_left.mpr
        ((TES.atTime_subset_of_mem_over (C.behavior_subset hτCC) t).trans (hCE ▸ hR1sub))
    rw [hτCsub, hCE] at hrelt
    rw [← hrelt]
    have ht1 : (table4R1Trace n₁ (n₁ + 1) (n₁ + 2) (n₁ + 3) n₅ x₁ y₁).time =
        (TES.constNat (∅ : Set (CPSEvent ℕ))).time := table4R1Trace_time _ _ _ _ _ _ _
    have ht2 : τ₂.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time := by
      rw [hτ₂eq]; exact table4R2Trace_time _ _ _ _ _ _ _
    have ht3 : τ₃.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time := by
      rw [hτ₃eq]; exact table4R3Trace_time _ _ _ _ _
    have htr : σ_rel.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time := by
      rw [hσ_rel_eq]; exact periodic_unitTime _
    have h12 := union_obs_of_time_eq (ht1.trans ht2.symm)
    have h123 := union_obs_of_time_eq ((h12.1.trans ht1).trans ht3.symm)
    have hnet := union_obs_of_time_eq (((h123.1.trans h12.1).trans ht1).trans htr.symm)
    have hσ_mem := mem_sortingGrid_behavior_iff.mp hσ
    have hS := union_obs_of_time_eq
      ((hnet.1.trans ((h123.1.trans h12.1).trans ht1)).trans hσ_mem.2.1.symm)
    have hStime : (((((table4R1Trace n₁ (n₁ + 1) (n₁ + 2) (n₁ + 3) n₅ x₁ y₁).union τ₂).union
        τ₃).union σ_rel).union σ).time =
        (table4R1Trace n₁ (n₁ + 1) (n₁ + 2) (n₁ + 3) n₅ x₁ y₁).time :=
      hS.1.trans (hnet.1.trans (h123.1.trans h12.1))
    by_cases ht : t ∈ (table4R1Trace n₁ (n₁ + 1) (n₁ + 2) (n₁ + 3) n₅ x₁ y₁).dom
    · obtain ⟨k, rfl⟩ := TES.mem_dom_iff.mp ht
      have htk : (((((table4R1Trace n₁ (n₁ + 1) (n₁ + 2) (n₁ + 3) n₅ x₁ y₁).union τ₂).union
          τ₃).union σ_rel).union σ).time k =
          (table4R1Trace n₁ (n₁ + 1) (n₁ + 2) (n₁ + 3) n₅ x₁ y₁).time k :=
        congrFun (congrArg DFunLike.coe hStime) k
      conv_lhs => rw [← htk, TES.atTime_time, hS.2 k, hnet.2 k, h123.2 k, h12.2 k]
      rw [TES.atTime_time]
      ext e
      simp only [Set.mem_inter_iff, Set.mem_union]
      constructor
      · rintro ⟨(((he1 | he2) | he3) | her) | heσ, heR⟩
        · exact he1
        · exact False.elim ((Set.disjoint_left.mp (robotInterface_disjoint (by decide : 1 ≠ 2)))
            heR (TES.mem_over_iff.mp (table4SchedR2_interface ▸ table4SchedR2.behavior_subset
              ⟨m₁, m₅, x₂, y₂, hm15, hx21, hx22, hy21, hy22, hτ₂eq⟩) k he2))
        · exact False.elim ((Set.disjoint_left.mp (robotInterface_disjoint (by decide : 1 ≠ 3)))
            heR (TES.mem_over_iff.mp (table4R3_interface ▸ table4R3.behavior_subset
              (mem_table4R3_behavior_iff.mpr
                ⟨k₁, k₂, k₃, x₃, y₃, hk12, hk23, hx31, hx32, hy31, hy32, hτ₃eq⟩)) k he3))
        · have herI := TES.mem_over_iff.mp
            (r3ReleaseAfterN2.behavior_subset ⟨m_rel, hσ_rel_eq⟩) k her
          rcases herI with rfl | rfl
          · exact absurd heR (evN2_not_mem_R13 (by decide))
          · exact absurd heR (evE3_not_mem_R12 (by decide))
        · exact False.elim (gridEvent_not_mem_robotInterface1
            (TES.mem_over_iff.mp hσ_mem.1 k heσ) heR)
      · intro he1
        exact ⟨Or.inl (Or.inl (Or.inl (Or.inl he1))), TES.mem_over_iff.mp
          (table4R1Trace_mem_over ⟨hx11, hx12⟩ ⟨hy11, hy12⟩) k he1⟩
    · have htS : t ∉ (((((table4R1Trace n₁ (n₁ + 1) (n₁ + 2) (n₁ + 3) n₅ x₁ y₁).union τ₂).union
          τ₃).union σ_rel).union σ).dom := by rwa [TES.dom_eq_of_time_eq hStime]
      rw [TES.atTime_of_not_mem_dom htS, TES.atTime_of_not_mem_dom ht, Set.empty_inter]
  have hn : n₁ < n₁ + 1 ∧ n₁ + 1 < n₁ + 2 ∧ n₁ + 2 < n₁ + 3 ∧ n₁ + 3 < n₅ := by omega
  have hm1 : ∀ k : ℕ, schedMoveBad n₁ n₅ k 1 =
      if k = n₁ then some .north else if k = n₁ + 1 then some .west
      else if k = n₁ + 2 then some .west else if k = n₁ + 3 then some .south else none :=
    fun k => rfl
  have hm23_le : ∀ k : ℕ, k ≤ n₅ →
      schedMoveBad n₁ n₅ k 2 = none ∧ schedMoveBad n₁ n₅ k 3 = none := fun k hk => by
    dsimp only [schedMoveBad]; constructor <;> split_ifs <;> first | rfl | omega
  have hm23_ge : ∀ k : ℕ, n₅ + 5 ≤ k →
      schedMoveBad n₁ n₅ k 2 = none ∧ schedMoveBad n₁ n₅ k 3 = none := fun k hk => by
    dsimp only [schedMoveBad]; constructor <;> split_ifs <;> first | rfl | omega
  have htraj := delayed23_traj_spec hn (schedMoveBad n₁ n₅) hm1 hm23_le hm23_ge
  obtain ⟨x₂', y₂', hx₂', hy₂', hr2⟩ : ∃ x y : ℤ,
      (gridTraj (schedMoveBad n₁ n₅) (n₅ + 5) 2).1 = x ∧
      (gridTraj (schedMoveBad n₁ n₅) (n₅ + 5) 2).2 = y ∧
      1 ≤ x ∧ x ≤ 3 ∧ 0 ≤ y ∧ y ≤ 1 :=
    ⟨_, _, rfl, rfl, gridTraj_inRect (schedMoveBad n₁ n₅) (n₅ + 5) 2 (Or.inr (Or.inl rfl))⟩
  obtain ⟨x₃', y₃', hx₃', hy₃', hr3⟩ : ∃ x y : ℤ,
      (gridTraj (schedMoveBad n₁ n₅) (n₅ + 5) 3).1 = x ∧
      (gridTraj (schedMoveBad n₁ n₅) (n₅ + 5) 3).2 = y ∧
      1 ≤ x ∧ x ≤ 3 ∧ 0 ≤ y ∧ y ≤ 1 :=
    ⟨_, _, rfl, rfl, gridTraj_inRect (schedMoveBad n₁ n₅) (n₅ + 5) 3 (Or.inr (Or.inr rfl))⟩
  have hτ'_mem := scheduledRobotNetwork_mem_of_triple
    (n₁ := n₁) (n₅ := n₅) (m₁ := n₅ + 1) (m₅ := n₅ + 5) (k₃ := n₅ + 5)
    (x₁ := 1) (y₁ := 1) (x₂ := x₂') (y₂ := y₂') (x₃ := x₃') (y₃ := y₃')
    hn15 (by omega) (by omega) (by norm_num) (by norm_num)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  dsimp only at hτ'_mem
  have hmatch' := fieldRobotMatch_mkGrid
    (n₁ := n₁) (n₂ := n₁ + 1) (n₃ := n₁ + 2) (n₄ := n₁ + 3) (n₅ := n₅)
    (m₁ := n₅ + 1) (m₂ := n₅ + 2) (m₃ := n₅ + 3) (m₄ := n₅ + 4) (m₅ := n₅ + 5)
    (k₁ := n₅ + 2) (k₂ := n₅ + 3) (k₃ := n₅ + 5)
    (x₁ := 1) (y₁ := 1) (x₂ := x₂') (y₂ := y₂') (x₃ := x₃') (y₃ := y₃')
    hn ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega⟩ (schedMoveBad n₁ n₅)
    hm1 (fun k => by simp [schedMoveBad]) (fun k => by simp [schedMoveBad])
    (fun k hk => htraj.2.1 k hk)
    (fun k hk => by rw [htraj.2.2.1 k hk]; exact Prod.ext hx₂' hy₂')
    (fun k hk => by rw [htraj.2.2.2 k hk]; exact Prod.ext hx₃' hy₃')
  dsimp only at hmatch'
  have hS'_mem :
      (((table4R1Trace n₁ (n₁ + 1) (n₁ + 2) (n₁ + 3) n₅ 1 1).union
        (table4R2Trace (n₅ + 1) (n₅ + 2) (n₅ + 3) (n₅ + 4) (n₅ + 5) x₂' y₂')).union
        (table4R3Trace (n₅ + 2) (n₅ + 3) (n₅ + 5) x₃' y₃')).union
        (mkSortingGridTrace (schedMoveBad n₁ n₅) n₅ (n₅ + 5) (n₅ + 5)) ∈
        scheduledSortingSystem.behavior :=
    mem_fieldRobotProd_behavior_iff.mpr
      ⟨_, hτ'_mem, _,
        mkSortingGridTrace_mem_behavior (schedMoveBad n₁ n₅) n₅ (n₅ + 5) (n₅ + 5),
        fieldRobotRel_of_robot_field
          (by rw [scheduledRobotNetwork_interface]; exact hasRobotEvent_R123)
          (by rw [sortingGrid_interface]; exact not_hasRobotEvent_grid {1, 2, 3}) hmatch',
        rfl⟩
  exact delayed_single_robot_blocked_aux scheduledSortingSystem_interface hCE hsens hn hτCC
    (Or.inr ⟨x₁, y₁, hτC_eq⟩) (schedMoveBad n₁ n₅) hm1 hm23_le hm23_ge
    hr2 hr3 hS'_mem href

/-- Sharp coordination theorem (`main.tex:679-681`): on `scheduledSortingSystem`, the
minimalist coordinator `minimalistCoordinator` (`C₁₂` over `E_R(1, 1) ∪ {N(2)}`) has strictly
smaller interface than `scheduledSortingSystem`, belongs to `rightCoordinators`, and yields a
nonempty composite behavior. -/
theorem minimalist_coordinator_conforms :
    minimalistCoordinator.interface ⊂ scheduledSortingSystem.interface ∧
    minimalistCoordinator ∈
      rightCoordinators (syncSig (CPSEvent ℕ))
        (sortedComponent {1, 2, 3} sortingSystemInterface) scheduledSortingSystem ∧
    (syncProd scheduledSortingSystem minimalistCoordinator).behavior.Nonempty := by
  have hsubI : minimalistCoordinator.interface ⊆ sortingSystemInterface := by
    rw [minimalistCoordinator_interface, sortingSystemInterface_eq]
    rintro e (heR1 | heN2)
    · exact Or.inl (Or.inl (Or.inl heR1))
    · cases heN2; exact Or.inl (Or.inl (Or.inr evN2_mem_R2))
  have hssub : minimalistCoordinator.interface ⊂ scheduledSortingSystem.interface := by
    rw [scheduledSortingSystem_interface, sortingSystemInterface_eq,
      Set.ssubset_iff_of_subset (by rwa [← sortingSystemInterface_eq])]
    refine ⟨evE3, Or.inl (Or.inr evE3_mem_R3), ?_⟩
    rw [minimalistCoordinator_interface]
    rintro (heR1 | heN2)
    · exact evE3_not_mem_R12 (by decide) heR1
    · cases heN2
  have hne0 : minimalistCoordinator ≠ Component.zero (CPSEvent ℕ) := by
    intro h0
    have hEq := congrArg Component.interface h0
    have hmem : evN1 ∈ minimalistCoordinator.interface :=
      minimalistCoordinator_interface ▸ Or.inl evN1_mem_R1
    rw [hEq, Component.zero_interface] at hmem
    exact hmem
  have href :
      (Component.prod (syncSig (CPSEvent ℕ)) minimalistCoordinator scheduledSortingSystem).Refines
        (sortedComponent {1, 2, 3} sortingSystemInterface) := by
    rw [← syncProd_eq_prod, Component.refines_iff]
    refine ⟨by rw [syncProd_interface, scheduledSortingSystem_interface,
        sortedComponent_interface, Set.union_eq_right.mpr hsubI], fun η hη => ?_⟩
    obtain ⟨τC, hτCC, ηS, hηS, hrelC, rfl⟩ := mem_syncProd_behavior_iff.mp hη
    obtain ⟨τ_net, hτ_net, σ, hσ, hrelRF, rfl⟩ := mem_fieldRobotProd_behavior_iff.mp hηS
    rw [scheduledRobotNetwork_interface, sortingGrid_interface] at hrelRF
    have hmatch := fieldRobotMatch_of_fieldRobotRel
      hasRobotEvent_R123 (not_hasRobotEvent_grid {1, 2, 3}) hrelRF
    obtain ⟨τ₁₂₃, hτ₁₂₃, σ_rel, hσ_rel, hrel_rel, rfl⟩ := mem_syncProd_behavior_iff.mp hτ_net
    rw [syncProd_behavior_of_disjoint schedR12_disjoint_R3] at hτ₁₂₃
    obtain ⟨τ₁₂, hτ₁₂, τ₃, hτ₃, rfl⟩ := hτ₁₂₃
    rw [syncProd_behavior_of_disjoint (robotInterface_disjoint (by decide))] at hτ₁₂
    obtain ⟨τ₁, hτ₁, τ₂, hτ₂, rfl⟩ := hτ₁₂
    rcases hτ₁ with ⟨n₁, n₅, x₁, y₁, hn15, hx11, hx12, hy11, hy12, rfl⟩
    rcases hτ₂ with ⟨m₁, m₅, x₂, y₂, hm15, hx21, hx22, hy21, hy22, hτ₂eq⟩
    rw [mem_table4R3_behavior_iff] at hτ₃
    rcases hτ₃ with ⟨k₁, k₂, k₃, x₃, y₃, hk12, hk23, hx31, hx32, hy31, hy32, hτ₃eq⟩
    rcases hσ_rel with ⟨m, hσ_rel_eq⟩
    have ht1 : (table4R1Trace n₁ (n₁ + 1) (n₁ + 2) (n₁ + 3) n₅ x₁ y₁).time =
        (TES.constNat (∅ : Set (CPSEvent ℕ))).time := table4R1Trace_time _ _ _ _ _ _ _
    have ht2 : τ₂.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time := by
      rw [hτ₂eq]; exact table4R2Trace_time _ _ _ _ _ _ _
    have ht3 : τ₃.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time := by
      rw [hτ₃eq]; exact table4R3Trace_time _ _ _ _ _
    have htr : σ_rel.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time := by
      rw [hσ_rel_eq]; exact periodic_unitTime _
    have h12 := union_obs_of_time_eq (ht1.trans ht2.symm)
    have h123 := union_obs_of_time_eq ((h12.1.trans ht1).trans ht3.symm)
    have hnet := union_obs_of_time_eq (((h123.1.trans h12.1).trans ht1).trans htr.symm)
    have hnet_time : ((((table4R1Trace n₁ (n₁ + 1) (n₁ + 2) (n₁ + 3) n₅ x₁ y₁).union τ₂).union
        τ₃).union σ_rel).time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time :=
      hnet.1.trans ((h123.1.trans h12.1).trans ht1)
    have hS := union_obs_of_time_eq (hnet_time.trans (mem_sortingGrid_behavior_iff.mp hσ).2.1.symm)
    have hm_eq : m = m₁ := by
      have hevN2_r : evN2 ∈ σ_rel.atTime (σ_rel.time m) := by
        rw [TES.atTime_time, hσ_rel_eq, TES.periodic_obs]; simp
      have hevN2_123 := (syncRel_mem_iff hrel_rel (by
        rw [syncProd_interface, syncProd_interface]; exact Or.inl (Or.inr evN2_mem_R2))
        (Or.inl rfl)).mpr hevN2_r
      have htk :
          (((table4R1Trace n₁ (n₁ + 1) (n₁ + 2) (n₁ + 3) n₅ x₁ y₁).union τ₂).union τ₃).time m =
          σ_rel.time m :=
        congrFun (congrArg DFunLike.coe (((h123.1.trans h12.1).trans ht1).trans htr.symm)) m
      rw [← htk, TES.atTime_time, h123.2, h12.2] at hevN2_123
      rcases hevN2_123 with (he1 | he2) | he3
      · exact absurd (TES.mem_over_iff.mp (table4R1Trace_mem_over ⟨hx11, hx12⟩ ⟨hy11, hy12⟩) m he1)
          (evN2_not_mem_R13 (by decide))
      · rw [hτ₂eq, table4R2_obs_eq] at he2
        simp only [Set.mem_union] at he2
        rcases he2 with (((h | h) | h) | h) | h
        · split_ifs at h with hkm
          · exact hkm
          · exact False.elim h
        · split_ifs at h <;> cases h
        · split_ifs at h <;> cases h
        · split_ifs at h <;> cases h
        · split_ifs at h <;> cases h
      · rw [hτ₃eq] at he3
        exact absurd (TES.mem_over_iff.mp (table4R3Trace_mem_over ⟨hx31, hx32⟩ ⟨hy31, hy32⟩) m he3)
          (evN2_not_mem_R13 (by decide))
    subst hm_eq
    have hevE3_at : ∀ a : ℕ, (a = m + 1 ∨ a = m + 2) → (a = k₁ ∨ a = k₂) := by
      intro a ha
      have hevE3_r : evE3 ∈ σ_rel.atTime (σ_rel.time a) := by
        rw [TES.atTime_time, hσ_rel_eq, TES.periodic_obs]; simp [ha]
      have hevE3_123 := (syncRel_mem_iff hrel_rel (by
        rw [syncProd_interface, syncProd_interface, table4R3_interface]; exact Or.inr evE3_mem_R3)
        (Or.inr rfl)).mpr hevE3_r
      have htk :
          (((table4R1Trace n₁ (n₁ + 1) (n₁ + 2) (n₁ + 3) n₅ x₁ y₁).union τ₂).union τ₃).time a =
          σ_rel.time a :=
        congrFun (congrArg DFunLike.coe (((h123.1.trans h12.1).trans ht1).trans htr.symm)) a
      rw [← htk, TES.atTime_time, h123.2, h12.2] at hevE3_123
      rcases hevE3_123 with (he1 | he2) | he3
      · exact absurd (TES.mem_over_iff.mp (table4R1Trace_mem_over ⟨hx11, hx12⟩ ⟨hy11, hy12⟩) a he1)
          (evE3_not_mem_R12 (by decide))
      · rw [hτ₂eq] at he2
        exact absurd (TES.mem_over_iff.mp (table4R2Trace_mem_over ⟨hx21, hx22⟩ ⟨hy21, hy22⟩) a he2)
          (evE3_not_mem_R12 (by decide))
      · rw [hτ₃eq, table4R3_obs_eq] at he3
        simp only [Set.mem_union] at he3
        rcases he3 with (h | h) | h
        · split_ifs at h with hka
          · exact Or.inl hka
          · exact False.elim h
        · split_ifs at h with hka
          · exact Or.inr hka
          · exact False.elim h
        · split_ifs at h <;> cases h
    have hk1_eq : k₁ = m + 1 := by
      have ha1 := hevE3_at (m + 1) (Or.inl rfl)
      have ha2 := hevE3_at (m + 2) (Or.inr rfl)
      omega
    have hk2_eq : k₂ = m + 2 := by
      have ha1 := hevE3_at (m + 1) (Or.inl rfl)
      have ha2 := hevE3_at (m + 2) (Or.inr rfl)
      omega
    subst hk1_eq hk2_eq
    have hn1_eq : n₁ = m + 1 := by
      let t₁ := (table4R1Trace n₁ (n₁ + 1) (n₁ + 2) (n₁ + 3) n₅ x₁ y₁).time n₁
      have hevN1_S : evN1 ∈ (((((table4R1Trace n₁ (n₁ + 1) (n₁ + 2) (n₁ + 3) n₅ x₁ y₁).union
          τ₂).union τ₃).union σ_rel).union σ).atTime t₁ := by
        have htk : (((((table4R1Trace n₁ (n₁ + 1) (n₁ + 2) (n₁ + 3) n₅ x₁ y₁).union τ₂).union
            τ₃).union σ_rel).union σ).time n₁ = t₁ :=
          congrFun (congrArg DFunLike.coe (hS.1.trans (hnet.1.trans (h123.1.trans h12.1)))) n₁
        rw [← htk, TES.atTime_time, hS.2, hnet.2, h123.2, h12.2]
        left; left; left; left; rw [table4R1_obs_eq]; simp
      have hevN1_C := (syncRel_mem_iff hrelC
        (by rw [minimalistCoordinator_interface]; exact Or.inl evN1_mem_R1)
        (by
          rw [scheduledSortingSystem_interface, sortingSystemInterface_eq]
          exact Or.inl (Or.inl (Or.inl evN1_mem_R1)))).mpr
        hevN1_S
      obtain ⟨t₂, ht12, hevN2_C⟩ :=
        (mem_minimalistCoordinator_behavior_iff.mp hτCC).2 t₁ hevN1_C
      have hevN2_S := (syncRel_mem_iff hrelC
        (by rw [minimalistCoordinator_interface]; exact Or.inr rfl)
        (by
          rw [scheduledSortingSystem_interface, sortingSystemInterface_eq]
          exact Or.inl (Or.inl (Or.inr evN2_mem_R2)))).mp
        hevN2_C
      have ht₂_dom : t₂ ∈ (((((table4R1Trace n₁ (n₁ + 1) (n₁ + 2) (n₁ + 3) n₅ x₁ y₁).union
          τ₂).union τ₃).union σ_rel).union σ).dom := by
        by_contra hn; rw [TES.atTime_of_not_mem_dom hn] at hevN2_S; exact hevN2_S
      rw [TES.dom_eq_of_time_eq ((hS.1.trans hnet_time).trans ht1.symm)] at ht₂_dom
      obtain ⟨j, hj⟩ := TES.mem_dom_iff.mp ht₂_dom
      have hj_eq : n₁ = j + 1 := by
        have hv1 : t₁.1 = (n₁ : ℝ) + 1 :=
          table4R1Trace_time_val n₁ (n₁ + 1) (n₁ + 2) (n₁ + 3) n₅ x₁ y₁ n₁
        have hv2 : t₂.1 = (j : ℝ) + 1 := by
          rw [← hj]
          exact table4R1Trace_time_val n₁ (n₁ + 1) (n₁ + 2) (n₁ + 3) n₅ x₁ y₁ j
        exact_mod_cast (by linarith : (n₁ : ℝ) = (j : ℝ) + 1)
      have htkj : (((((table4R1Trace n₁ (n₁ + 1) (n₁ + 2) (n₁ + 3) n₅ x₁ y₁).union τ₂).union
          τ₃).union σ_rel).union σ).time j = t₂ := by
        rw [← hj]
        exact congrFun (congrArg DFunLike.coe ((hS.1.trans hnet_time).trans ht1.symm)) j
      rw [← htkj, TES.atTime_time, hS.2, hnet.2, h123.2, h12.2] at hevN2_S
      have hj_m : j = m := by
        rcases hevN2_S with (((he1 | he2) | he3) | her) | heσ
        · exact absurd (TES.mem_over_iff.mp (table4R1Trace_mem_over ⟨hx11, hx12⟩ ⟨hy11, hy12⟩)
            j he1) (evN2_not_mem_R13 (by decide))
        · rw [hτ₂eq, table4R2_obs_eq] at he2
          simp only [Set.mem_union] at he2
          rcases he2 with (((h | h) | h) | h) | h
          · split_ifs at h with hjm
            · exact hjm
            · exact False.elim h
          · split_ifs at h <;> cases h
          · split_ifs at h <;> cases h
          · split_ifs at h <;> cases h
          · split_ifs at h <;> cases h
        · rw [hτ₃eq] at he3
          exact absurd (TES.mem_over_iff.mp (table4R3Trace_mem_over ⟨hx31, hx32⟩ ⟨hy31, hy32⟩)
            j he3) (evN2_not_mem_R13 (by decide))
        · rw [hσ_rel_eq, TES.periodic_obs] at her
          rcases her with h1 | h2
          · split_ifs at h1 with hjm
            · exact hjm
            · exact False.elim h1
          · split_ifs at h2 <;> cases h2
        · have hG := TES.mem_over_iff.mp (mem_sortingGrid_behavior_iff.mp hσ).1 j heσ
          rw [mem_gridInterface_iff] at hG
          rcases hG with ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, hEq⟩ <;> cases hEq
      omega
    subst hn1_eq
    obtain ⟨hσover, hσtime, move, hmove_iff, hσpos⟩ := mem_sortingGrid_behavior_iff.mp hσ
    have hmove_mem : ∀ (k i : ℕ) (d : Direction), (i = 1 ∨ i = 2 ∨ i = 3) →
        (move k i = some d ↔ CPSEvent.robotMove i d 1 ∈
          (((((table4R1Trace (m + 1) (m + 2) (m + 3) (m + 4) n₅ x₁ y₁).union τ₂).union
            τ₃).union σ_rel).obs k)) := by
      intro k i d hi
      rw [← hmove_iff k i d hi]
      have htk : ((((table4R1Trace (m + 1) (m + 2) (m + 3) (m + 4) n₅ x₁ y₁).union τ₂).union
          τ₃).union σ_rel).time k = σ.time k :=
        congrFun (congrArg DFunLike.coe (hnet_time.trans hσtime.symm)) k
      have hm := (fieldRobotMatch_iff.mp hmatch).2 (σ.time k) i d 1 zero_le_one
      rw [← htk, TES.atTime_time, htk, TES.atTime_time] at hm
      exact hm.symm
    have hm1 : ∀ k : ℕ, move k 1 =
        if k = m + 1 then some .north else if k = m + 2 then some .west
        else if k = m + 3 then some .west else if k = m + 4 then some .south else none := by
      intro k
      have hiff : ∀ d : Direction, move k 1 = some d ↔
          (if k = m + 1 then some .north else if k = m + 2 then some .west
           else if k = m + 3 then some .west
           else if k = m + 4 then some .south else none) = some d := by
        intro d
        rw [hmove_mem k 1 d (Or.inl rfl), hnet.2, h123.2, h12.2]
        constructor
        · rintro (((he1 | he2) | he3) | her)
          · rw [table4R1_obs_eq] at he1
            simp only [Set.mem_union] at he1
            rcases he1 with (((h | h) | h) | h) | h
            · split_ifs at h with hk
              · cases h; simp [hk]
              · exact False.elim h
            · split_ifs at h with hk
              · cases h; split_ifs <;> first | rfl | omega
              · exact False.elim h
            · split_ifs at h with hk
              · cases h; split_ifs <;> first | rfl | omega
              · exact False.elim h
            · split_ifs at h with hk
              · cases h; split_ifs <;> first | rfl | omega
              · exact False.elim h
            · split_ifs at h <;> cases h
          · exact absurd (TES.mem_over_iff.mp (table4SchedR2_interface ▸
              table4SchedR2.behavior_subset
                ⟨m, m₅, x₂, y₂, hm15, hx21, hx22, hy21, hy22, hτ₂eq⟩) k he2)
              (Set.disjoint_left.mp (robotInterface_disjoint (by decide : 1 ≠ 2))
                (mem_robotInterface_iff.mpr (Or.inl ⟨d, 1, zero_le_one, le_refl 1, rfl⟩)))
          · exact absurd (TES.mem_over_iff.mp (table4R3_interface ▸ table4R3.behavior_subset
              (mem_table4R3_behavior_iff.mpr
                ⟨m + 1, m + 2, k₃, x₃, y₃, Nat.lt_succ_self _, hk23,
                  hx31, hx32, hy31, hy32, hτ₃eq⟩)) k he3)
              (Set.disjoint_left.mp (robotInterface_disjoint (by decide : 1 ≠ 3))
                (mem_robotInterface_iff.mpr (Or.inl ⟨d, 1, zero_le_one, le_refl 1, rfl⟩)))
          · have herI := TES.mem_over_iff.mp
              (r3ReleaseAfterN2.behavior_subset ⟨m, hσ_rel_eq⟩) k her
            rcases herI with hEq | hEq <;> cases hEq
        · intro hd
          left; left; left; rw [table4R1_obs_eq]
          split_ifs at hd with h1 h2 h3 h4 <;> cases hd
          · rw [← evN1_def]; simp [h1]
          · rw [← evW1_def]; simp [h2]
          · rw [← evW1_def]; simp [h3]
          · rw [← evS1_def]; simp [h4]
      cases hval : move k 1 with
      | none =>
        by_contra hne
        cases hrhs : (if k = m + 1 then some Direction.north
          else if k = m + 2 then some Direction.west
          else if k = m + 3 then some Direction.west
          else if k = m + 4 then some Direction.south else none) with
        | none => exact hne hrhs.symm
        | some d => have := (hiff d).mpr hrhs; rw [hval] at this; cases this
      | some d => exact ((hiff d).mp hval).symm
    have hm2 : ∀ k : ℕ, move k 2 =
        if k = m then some .north else if k = m + 1 then some .west
        else if k = m + 2 then some .south else if k = m + 3 then some .east else none := by
      intro k
      have hiff : ∀ d : Direction, move k 2 = some d ↔
          (if k = m then some .north else if k = m + 1 then some .west
           else if k = m + 2 then some .south
           else if k = m + 3 then some .east else none) = some d := by
        intro d
        rw [hmove_mem k 2 d (Or.inr (Or.inl rfl)), hnet.2, h123.2, h12.2]
        constructor
        · rintro (((he1 | he2) | he3) | her)
          · exact absurd (TES.mem_over_iff.mp
              (table4R1Trace_mem_over ⟨hx11, hx12⟩ ⟨hy11, hy12⟩) k he1)
              (Set.disjoint_left.mp (robotInterface_disjoint (by decide : 2 ≠ 1))
                (mem_robotInterface_iff.mpr (Or.inl ⟨d, 1, zero_le_one, le_refl 1, rfl⟩)))
          · rw [hτ₂eq, table4R2_obs_eq] at he2
            simp only [Set.mem_union] at he2
            rcases he2 with (((h | h) | h) | h) | h
            · split_ifs at h with hk
              · cases h; simp [hk]
              · exact False.elim h
            · split_ifs at h with hk
              · cases h; split_ifs <;> first | rfl | omega
              · exact False.elim h
            · split_ifs at h with hk
              · cases h; split_ifs <;> first | rfl | omega
              · exact False.elim h
            · split_ifs at h with hk
              · cases h; split_ifs <;> first | rfl | omega
              · exact False.elim h
            · split_ifs at h <;> cases h
          · rw [hτ₃eq] at he3
            exact absurd (TES.mem_over_iff.mp
              (table4R3Trace_mem_over ⟨hx31, hx32⟩ ⟨hy31, hy32⟩) k he3)
              (Set.disjoint_left.mp (robotInterface_disjoint (by decide : 2 ≠ 3))
                (mem_robotInterface_iff.mpr (Or.inl ⟨d, 1, zero_le_one, le_refl 1, rfl⟩)))
          · rw [hσ_rel_eq, TES.periodic_obs] at her
            rcases her with h1 | h2
            · split_ifs at h1 with hk
              · cases h1; simp [hk]
              · exact False.elim h1
            · split_ifs at h2 <;> cases h2
        · intro hd
          left; left; right; rw [hτ₂eq, table4R2_obs_eq]
          split_ifs at hd with h1 h2 h3 h4 <;> cases hd
          · rw [← evN2_def]; simp [h1]
          · rw [← evW2_def]; simp [h2]
          · rw [← evS2_def]; simp [h3]
          · rw [← evE2_def]; simp [h4]
      cases hval : move k 2 with
      | none =>
        by_contra hne
        cases hrhs : (if k = m then some Direction.north
          else if k = m + 1 then some Direction.west
          else if k = m + 2 then some Direction.south
          else if k = m + 3 then some Direction.east else none) with
        | none => exact hne hrhs.symm
        | some d => have := (hiff d).mpr hrhs; rw [hval] at this; cases this
      | some d => exact ((hiff d).mp hval).symm
    have hm3 : ∀ k : ℕ, move k 3 =
        if k = m + 1 then some .east else if k = m + 2 then some .east else none := by
      intro k
      have hiff : ∀ d : Direction, move k 3 = some d ↔
          (if k = m + 1 then some .east
           else if k = m + 2 then some .east else none) = some d := by
        intro d
        rw [hmove_mem k 3 d (Or.inr (Or.inr rfl)), hnet.2, h123.2, h12.2]
        constructor
        · rintro (((he1 | he2) | he3) | her)
          · exact absurd (TES.mem_over_iff.mp
              (table4R1Trace_mem_over ⟨hx11, hx12⟩ ⟨hy11, hy12⟩) k he1)
              (Set.disjoint_left.mp (robotInterface_disjoint (by decide : 3 ≠ 1))
                (mem_robotInterface_iff.mpr (Or.inl ⟨d, 1, zero_le_one, le_refl 1, rfl⟩)))
          · rw [hτ₂eq] at he2
            exact absurd (TES.mem_over_iff.mp
              (table4R2Trace_mem_over ⟨hx21, hx22⟩ ⟨hy21, hy22⟩) k he2)
              (Set.disjoint_left.mp (robotInterface_disjoint (by decide : 3 ≠ 2))
                (mem_robotInterface_iff.mpr (Or.inl ⟨d, 1, zero_le_one, le_refl 1, rfl⟩)))
          · rw [hτ₃eq, table4R3_obs_eq] at he3
            simp only [Set.mem_union] at he3
            rcases he3 with (h | h) | h
            · split_ifs at h with hk
              · cases h; simp [hk]
              · exact False.elim h
            · split_ifs at h with hk
              · cases h; split_ifs <;> rfl
              · exact False.elim h
            · split_ifs at h <;> cases h
          · rw [hσ_rel_eq, TES.periodic_obs] at her
            rcases her with h1 | h2
            · split_ifs at h1 <;> cases h1
            · split_ifs at h2 with hk
              · cases h2; split_ifs <;> first | rfl | omega
              · exact False.elim h2
        · intro hd
          left; right; rw [hτ₃eq, table4R3_obs_eq]
          split_ifs at hd with h1 h2 <;> cases hd
          · rw [← evE3_def]; simp [h1]
          · rw [← evE3_def]; simp [h2]
      cases hval : move k 3 with
      | none =>
        by_contra hne
        cases hrhs : (if k = m + 1 then some Direction.east
          else if k = m + 2 then some Direction.east else none) with
        | none => exact hne hrhs.symm
        | some d => have := (hiff d).mpr hrhs; rw [hval] at this; cases this
      | some d => exact ((hiff d).mp hval).symm
    have hgood := coordinatedGood_traj_spec m move hm1 hm2 hm3
    let K : ℕ := max n₅ (max m₅ k₃)
    have hK1 : m + 5 ≤ K := by omega
    have hK2 : m + 4 ≤ K := by omega
    have hK3 : m + 3 ≤ K := by omega
    have hpos_of_read : ∀ {i : ℕ} {rx ry : ℤ} {tx ty : ℤ},
        CPSEvent.robotRead i rx ry ∈
          (((((table4R1Trace (m + 1) (m + 2) (m + 3) (m + 4) n₅ x₁ y₁).union τ₂).union
            τ₃).union σ_rel).obs K) →
        gridTraj move K i = (tx, ty) → 0 ≤ tx → 0 ≤ ty →
        CPSEvent.fieldPos i (tx.toNat : ℝ) (ty.toNat : ℝ) ∈ σ.obs K := by
      intro i rx ry tx ty hread htraj htx hty
      have htk : ((((table4R1Trace (m + 1) (m + 2) (m + 3) (m + 4) n₅ x₁ y₁).union τ₂).union
          τ₃).union σ_rel).time K = σ.time K :=
        congrFun (congrArg DFunLike.coe (hnet_time.trans hσtime.symm)) K
      have hread_at : CPSEvent.robotRead i rx ry ∈
          ((((table4R1Trace (m + 1) (m + 2) (m + 3) (m + 4) n₅ x₁ y₁).union τ₂).union
            τ₃).union σ_rel).atTime (σ.time K) := by
        rw [← htk, TES.atTime_time]; exact hread
      obtain ⟨x, y, hfp_at, _, _⟩ :=
        (fieldRobotMatch_iff.mp hmatch).1 (σ.time K) i rx ry |>.mp hread_at
      rw [TES.atTime_time] at hfp_at
      have hG := TES.mem_over_iff.mp hσover K hfp_at
      rw [mem_gridInterface_iff] at hG
      rcases hG with ⟨i', _, xn, yn, hEq⟩ | ⟨_, _, _, _, hEq⟩
      · injection hEq with hid hx hy; subst hid hx hy
        obtain ⟨_, hxy⟩ := hσpos K i xn yn hfp_at
        have hxy1 : (xn : ℤ) = tx := by rw [htraj] at hxy; exact congrArg Prod.fst hxy
        have hxy2 : (yn : ℤ) = ty := by rw [htraj] at hxy; exact congrArg Prod.snd hxy
        have hxn : xn = tx.toNat := by omega
        have hyn : yn = ty.toNat := by omega
        rwa [← hxn, ← hyn]
      · cases hEq
    refine mem_sortedComponent_behavior_iff.mpr ⟨?_, σ.time K, fun i hi => ?_⟩
    · have hmem := TES.union_mem_over (minimalistCoordinator.behavior_subset hτCC)
        (scheduledSortingSystem.behavior_subset hηS)
      simpa only [scheduledSortingSystem_interface, Set.union_eq_right.mpr hsubI] using hmem
    · rw [TES.atTime_union, TES.atTime_union]
      right; right
      rw [TES.atTime_time]
      rcases hi with rfl | rfl | rfl
      · simpa using hpos_of_read (rx := x₁) (ry := y₁) (tx := 1) (ty := 0)
          (by rw [hnet.2, h123.2, h12.2]; left; left; left; rw [table4R1_obs_eq]
              exact Or.inr (by simp [K]))
          (hgood.1 K hK1) (by norm_num) (by norm_num)
      · simpa using hpos_of_read (rx := x₂) (ry := y₂) (tx := 2) (ty := 0)
          (by rw [hnet.2, h123.2, h12.2]; left; left; right; rw [hτ₂eq, table4R2_obs_eq]
              exact Or.inr (by simp [K]))
          (hgood.2.1 K hK2) (by norm_num) (by norm_num)
      · simpa using hpos_of_read (rx := x₃) (ry := y₃) (tx := 3) (ty := 0)
          (by rw [hnet.2, h123.2, h12.2]; left; right; rw [hτ₃eq, table4R3_obs_eq]
              exact Or.inr (by simp [K]))
          (hgood.2.2 K hK3) (by norm_num) (by norm_num)
  refine ⟨hssub, mem_rightCoordinators_iff.mpr ⟨hne0, href⟩, ?_⟩
  let moveGood : ℕ → ℕ → Option Direction := fun k i =>
    if i = 1 then
      if k = 1 then some .north else if k = 2 then some .west
      else if k = 3 then some .west else if k = 4 then some .south else none
    else if i = 2 then
      if k = 0 then some .north else if k = 1 then some .west
      else if k = 2 then some .south else if k = 3 then some .east else none
    else if i = 3 then
      if k = 1 then some .east else if k = 2 then some .east else none
    else none
  have hgood := coordinatedGood_traj_spec 0 moveGood
    (fun k => by simp [moveGood]) (fun k => by simp [moveGood]) (fun k => by simp [moveGood])
  let τ₁ := table4R1Trace 1 2 3 4 5 1 0
  let τ₂ := table4R2Trace 0 1 2 3 4 2 0
  let τ₃ := table4R3Trace 1 2 3 3 0
  let τ := (τ₁.union τ₂).union τ₃
  let σ := mkSortingGridTrace moveGood 5 4 3
  have hτ_mem := scheduledRobotNetwork_mem_of_triple
    (n₁ := 1) (n₅ := 5) (m₁ := 0) (m₅ := 4) (k₃ := 3)
    (x₁ := 1) (y₁ := 0) (x₂ := 2) (y₂ := 0) (x₃ := 3) (y₃ := 0)
    (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmatch := fieldRobotMatch_mkGrid
    (n₁ := 1) (n₂ := 2) (n₃ := 3) (n₄ := 4) (n₅ := 5)
    (m₁ := 0) (m₂ := 1) (m₃ := 2) (m₄ := 3) (m₅ := 4)
    (k₁ := 1) (k₂ := 2) (k₃ := 3)
    (x₁ := 1) (y₁ := 0) (x₂ := 2) (y₂ := 0) (x₃ := 3) (y₃ := 0)
    (by omega) (by omega) (by omega) moveGood
    (fun k => by simp [moveGood]) (fun k => by simp [moveGood]) (fun k => by simp [moveGood])
    (fun k hk => hgood.1 k hk) (fun k hk => hgood.2.1 k hk) (fun k hk => hgood.2.2 k hk)
  have hS_mem : τ.union σ ∈ scheduledSortingSystem.behavior :=
    mem_fieldRobotProd_behavior_iff.mpr
      ⟨τ, hτ_mem, σ, mkSortingGridTrace_mem_behavior moveGood 5 4 3,
        fieldRobotRel_of_robot_field
          (by rw [scheduledRobotNetwork_interface]; exact hasRobotEvent_R123)
          (by rw [sortingGrid_interface]; exact not_hasRobotEvent_grid {1, 2, 3}) hmatch,
        rfl⟩
  let τC : TES (CPSEvent ℕ) :=
    TES.periodic (fun k => τ₁.obs k ∪ (if k = 0 then {evN2} else ∅)) unitPeriod
  have hτC_over : τC ∈ TES.over (robotInterface 1 1 ∪ {evN2}) := by
    rw [TES.mem_over_iff]
    intro k e he
    simp only [τC, TES.periodic_obs, Set.mem_union] at he
    rcases he with h1 | h2
    · exact Or.inl (TES.mem_over_iff.mp
        (table4R1Trace_mem_over (x := 1) (y := 0) (by norm_num) (by norm_num)) k h1)
    · split_ifs at h2 with hk0
      · cases h2; exact Or.inr rfl
      · exact False.elim h2
  have hτC_mem : τC ∈ minimalistCoordinator.behavior := by
    refine mem_minimalistCoordinator_behavior_iff.mpr ⟨hτC_over, fun t₁ ht₁ => ?_⟩
    have ht₁_dom : t₁ ∈ τC.dom := by
      by_contra hn; rw [TES.atTime_of_not_mem_dom hn] at ht₁; exact ht₁
    obtain ⟨k, rfl⟩ := TES.mem_dom_iff.mp ht₁_dom
    rw [TES.atTime_time] at ht₁
    dsimp only [τC] at ht₁; rw [TES.periodic_obs] at ht₁; simp only [Set.mem_union] at ht₁
    dsimp only [τ₁] at ht₁; rw [table4R1_obs_eq] at ht₁; simp only [Set.mem_union] at ht₁
    have hk1 : k = 1 := by
      rcases ht₁ with ((((h | h) | h) | h) | h) | h
      · split_ifs at h with hk
        · exact hk
        · exact False.elim h
      · split_ifs at h <;> cases h
      · split_ifs at h <;> cases h
      · split_ifs at h <;> cases h
      · split_ifs at h <;> cases h
      · split_ifs at h <;> cases h
    subst hk1
    refine ⟨TES.natMulPos 0 unitPeriod, ?_, ?_⟩
    · rw [TES.periodic_time, TES.natMulPos_val, TES.natMulPos_val, unitPeriod_val]; norm_num
    · have ht0 : TES.natMulPos 0 unitPeriod = τC.time 0 := (TES.periodic_time _ unitPeriod 0).symm
      rw [ht0, TES.atTime_time]; simp [τC]
  have ht1 : τ₁.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time :=
    table4R1Trace_time _ _ _ _ _ _ _
  have ht2 : τ₂.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time :=
    table4R2Trace_time _ _ _ _ _ _ _
  have ht3 : τ₃.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time :=
    table4R3Trace_time _ _ _ _ _
  have htσ : σ.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time :=
    mkSortingGridTrace_time _ _ _ _
  have htC : τC.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time := periodic_unitTime _
  have h12 := union_obs_of_time_eq (ht1.trans ht2.symm)
  have h123 := union_obs_of_time_eq ((h12.1.trans ht1).trans ht3.symm)
  have hτ_time : τ.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time :=
    (h123.1.trans h12.1).trans ht1
  have hS_obs := union_obs_of_time_eq (hτ_time.trans htσ.symm)
  have hSC_time : (τ.union σ).time = τC.time := (hS_obs.1.trans hτ_time).trans htC.symm
  have hrel : syncRel scheduledSortingSystem.interface minimalistCoordinator.interface
      (τ.union σ) τC := by
    rw [syncRel_iff, scheduledSortingSystem_interface, sortingSystemInterface_eq,
      minimalistCoordinator_interface]
    intro t
    by_cases ht : t ∈ τC.dom
    · obtain ⟨k, rfl⟩ := TES.mem_dom_iff.mp ht
      have htk : (τ.union σ).time k = τC.time k := congrFun (congrArg DFunLike.coe hSC_time) k
      conv_lhs => rw [← htk, TES.atTime_time, hS_obs.2 k, h123.2 k, h12.2 k]
      rw [TES.atTime_time]
      have hτCobs : τC.obs k = τ₁.obs k ∪ (if k = 0 then {evN2} else ∅) :=
        TES.periodic_obs _ unitPeriod k
      ext e
      simp only [Set.mem_inter_iff, Set.mem_union]
      constructor
      · rintro ⟨((he1 | he2) | he3) | heσ, heC⟩
        · exact ⟨hτCobs ▸ Or.inl he1, Or.inl (Or.inl (Or.inl (TES.mem_over_iff.mp
            (table4R1Trace_mem_over (x := 1) (y := 0) (by norm_num) (by norm_num)) k he1)))⟩
        · rcases heC with heR1 | heN2
          · exact absurd (TES.mem_over_iff.mp
              (table4R2Trace_mem_over (x := 2) (y := 0) (by norm_num) (by norm_num)) k he2)
              (Set.disjoint_left.mp (robotInterface_disjoint (by decide : 1 ≠ 2)) heR1)
          · cases heN2
            dsimp only [τ₂] at he2; rw [table4R2_obs_eq] at he2; simp only [Set.mem_union] at he2
            rcases he2 with (((h | h) | h) | h) | h
            · split_ifs at h with hk0
              · cases h
                exact ⟨hτCobs ▸ Or.inr (by simp [hk0]), Or.inl (Or.inl (Or.inr evN2_mem_R2))⟩
              · exact False.elim h
            · split_ifs at h <;> cases h
            · split_ifs at h <;> cases h
            · split_ifs at h <;> cases h
            · split_ifs at h <;> cases h
        · rcases heC with heR1 | heN2
          · exact absurd (TES.mem_over_iff.mp
              (table4R3Trace_mem_over (x := 3) (y := 0) (by norm_num) (by norm_num)) k he3)
              (Set.disjoint_left.mp (robotInterface_disjoint (by decide : 1 ≠ 3)) heR1)
          · cases heN2
            exact absurd (TES.mem_over_iff.mp
              (table4R3Trace_mem_over (x := 3) (y := 0) (by norm_num) (by norm_num)) k he3)
              (evN2_not_mem_R13 (by decide))
        · have hG := TES.mem_over_iff.mp (sortingGrid_interface ▸
            sortingGrid.behavior_subset (mkSortingGridTrace_mem_behavior moveGood 5 4 3)) k heσ
          rcases heC with heR1 | heN2
          · exact False.elim (gridEvent_not_mem_robotInterface1 hG heR1)
          · cases heN2
            rw [mem_gridInterface_iff] at hG
            rcases hG with ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, hEq⟩ <;> cases hEq
      · rintro ⟨heC, _⟩
        rw [hτCobs] at heC
        rcases heC with h1 | h2
        · exact ⟨Or.inl (Or.inl (Or.inl h1)), Or.inl (TES.mem_over_iff.mp
            (table4R1Trace_mem_over (x := 1) (y := 0) (by norm_num) (by norm_num)) k h1)⟩
        · split_ifs at h2 with hk0
          · cases h2
            refine ⟨Or.inl (Or.inl (Or.inr ?_)), Or.inr rfl⟩
            dsimp only [τ₂]; rw [table4R2_obs_eq]; simp [hk0]
          · exact False.elim h2
    · have htS : t ∉ (τ.union σ).dom := by rwa [TES.dom_eq_of_time_eq hSC_time]
      rw [TES.atTime_of_not_mem_dom htS, TES.atTime_of_not_mem_dom ht]; simp
  exact ⟨(τ.union σ).union τC, mem_syncProd_behavior_iff.mpr ⟨_, hS_mem, τC, hτC_mem, hrel, rfl⟩⟩

end ScheduledThreeRobotSorting

end Papers.arxiv_2207_01048
