module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mouhamed Naby Ndiaye, El Houcine Bergou,
   Mounir Ghogho, Hajar El Hammouti, "Age-of-Updates Optimization for UAV-assisted Networks",
   arXiv:2209.05370, https://arxiv.org/abs/2209.05370. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05370.SystemModel

/-!
# Optimization Problem P Formulation

Formalization of Optimization Problem P, its objective function, feasibility constraints, and
intended-domain non-vacuity witnesses from Section III of Ndiaye, Bergou, Ghogho, and El Hammouti,
"Age-of-Updates Optimization for UAV-assisted Networks" (`arXiv:2209.05370`).

## Main declarations

- `Papers.arxiv_2209_05370.Schedule`: association probabilities and 3D UAV trajectory schedule.
- `Papers.arxiv_2209_05370.expectedAoUObjective`,
  `Papers.arxiv_2209_05370.IsFeasibleSchedule`, `Papers.arxiv_2209_05370.optimalExpectedAoU`:
  objective, constraints (13)–(17h), and infimal value of Problem P.
- `Papers.arxiv_2209_05370.feasibleSampleNetwork`,
  `Papers.arxiv_2209_05370.feasibleSampleSchedule`,
  `Papers.arxiv_2209_05370.feasibleSampleSchedule_isFeasible`: joint intended-domain
  non-vacuity witness for Problem P (together with `sampleNetwork_nlos_zero_infeasible`).

## Source correspondence

- Problem P constraints and objective (Section III, equations `(13)`–`(16)` and `(17a)`–`(17h)`):
  `Schedule`, `DeviceRateConstraint`, `UavRateConstraint`, `EnergyBudgetConstraint`,
  `CollisionAvoidanceConstraint`, `AssocProbConstraint`, `BoxBoundsConstraint`,
  `expectedAoUObjective`, `IsFeasibleSchedule`, `optimalExpectedAoU`.
- Intended-domain feasibility and benchmark sensitivity (Section III):
  `sampleNetwork_nlos_zero_infeasible`, `feasibleSampleNetwork`,
  `feasibleSampleNetwork_isWellPosed`, `feasibleSampleSchedule`,
  `feasibleSampleSchedule_isFeasible`, `feasibleSample_optimalExpectedAoU_bounds`.
-/

@[expose] public section

namespace Papers.arxiv_2209_05370

section ProblemP

/-- Decision schedule for the joint association and UAV trajectory problem: device-to-UAV
association probabilities `a`, UAV-to-BS association probabilities `b`, and 3D UAV positions `w`.
-/
@[ext]
structure Schedule (I U : Type*) where
  /-- Association probability `a_{i,u}[k]` from IoT device `i` to UAV `u` at slot `k`. -/
  a : I → U → ℕ → ℝ
  /-- Association probability `b_u[k]` from UAV `u` to the macro base station at slot `k`. -/
  b : U → ℕ → ℝ
  /-- 3D spatial position `w_u[k]` of UAV `u` at slot `k`. -/
  w : U → ℕ → EuclideanSpace ℝ (Fin 3)

/-- Expected global Age-of-Updates objective summed over positive time slots, UAVs, and IoT
devices for given age weights `T` and schedule `sched`. -/
noncomputable def expectedAoUObjective {I U : Type*} [Fintype I] [Fintype U]
    (net : UavNetwork I U) (T : I → U → ℕ → ℝ) (sched : Schedule I U) : ℝ :=
  ∑ k ∈ Finset.Icc 1 net.K, ∑ u : U, ∑ i : I,
    (T i u (k - 1) * sched.a i u (k - 1) + (1 - sched.b u k) -
      T i u (k - 1) * sched.a i u (k - 1) * sched.b u k)

/-- Unfolding lemma for `expectedAoUObjective`. -/
theorem expectedAoUObjective_def {I U : Type*} [Fintype I] [Fintype U]
    (net : UavNetwork I U) (T : I → U → ℕ → ℝ) (sched : Schedule I U) :
    expectedAoUObjective net T sched = ∑ k ∈ Finset.Icc 1 net.K, ∑ u : U, ∑ i : I,
      (T i u (k - 1) * sched.a i u (k - 1) + (1 - sched.b u k) -
        T i u (k - 1) * sched.a i u (k - 1) * sched.b u k) := rfl

/-- Factored form of `expectedAoUObjective` grouping each summand as `(T * a + 1) * (1 - b)`. -/
theorem expectedAoUObjective_eq_factor {I U : Type*} [Fintype I] [Fintype U]
    (net : UavNetwork I U) (T : I → U → ℕ → ℝ) (sched : Schedule I U) :
    expectedAoUObjective net T sched = ∑ k ∈ Finset.Icc 1 net.K, ∑ u : U, ∑ i : I,
      (T i u (k - 1) * sched.a i u (k - 1) + 1) * (1 - sched.b u k) := by
  rw [expectedAoUObjective_def]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- Nonnegativity of `expectedAoUObjective` when age weights are nonnegative, `a ≥ 0`, and
`b ≤ 1` on the time horizon. -/
theorem expectedAoUObjective_nonneg {I U : Type*} [Fintype I] [Fintype U]
    {net : UavNetwork I U} {T : I → U → ℕ → ℝ} {sched : Schedule I U}
    (hT : ∀ i u, ∀ k ∈ Finset.Icc 1 net.K, 0 ≤ T i u (k - 1))
    (ha : ∀ i u, ∀ k ≤ net.K, 0 ≤ sched.a i u k)
    (hb : ∀ u, ∀ k ≤ net.K, sched.b u k ≤ 1) : 0 ≤ expectedAoUObjective net T sched := by
  rw [expectedAoUObjective_eq_factor]
  refine Finset.sum_nonneg fun k hk => Finset.sum_nonneg fun u _ =>
    Finset.sum_nonneg fun i _ => ?_
  have hk_le : k ≤ net.K := (Finset.mem_Icc.mp hk).2
  exact mul_nonneg (add_nonneg (mul_nonneg (hT i u k hk)
    (ha i u (k - 1) ((Nat.sub_le k 1).trans hk_le))) zero_le_one)
    (sub_nonneg.mpr (hb u k hk_le))

/-- Expected uplink rate quality-of-service constraint for all IoT device-to-UAV links across the
active horizon. -/
def DeviceRateConstraint {I U : Type*} (net : UavNetwork I U)
    (ΔD : I → U → ℕ → ℂ) (sched : Schedule I U) : Prop :=
  ∀ i u, ∀ k ∈ Finset.Icc 1 net.K,
    net.rBarI ≤ sched.a i u k * deviceUavRate net sched.w (ΔD i u k) i u k

/-- Unfolding lemma for `DeviceRateConstraint`. -/
theorem deviceRateConstraint_def {I U : Type*} (net : UavNetwork I U)
    (ΔD : I → U → ℕ → ℂ) (sched : Schedule I U) :
    DeviceRateConstraint net ΔD sched ↔ ∀ i u, ∀ k ∈ Finset.Icc 1 net.K,
      net.rBarI ≤ sched.a i u k * deviceUavRate net sched.w (ΔD i u k) i u k := Iff.rfl

/-- Expected transmission rate quality-of-service constraint for all UAV-to-BS links across the
active horizon. -/
def UavRateConstraint {I U : Type*} (net : UavNetwork I U)
    (ΔU : U → ℕ → ℂ) (sched : Schedule I U) : Prop :=
  ∀ u, ∀ k ∈ Finset.Icc 1 net.K, net.rBarU ≤ sched.b u k * uavBsRate net sched.w (ΔU u k) u k

/-- Unfolding lemma for `UavRateConstraint`. -/
theorem uavRateConstraint_def {I U : Type*} (net : UavNetwork I U)
    (ΔU : U → ℕ → ℂ) (sched : Schedule I U) :
    UavRateConstraint net ΔU sched ↔ ∀ u, ∀ k ∈ Finset.Icc 1 net.K,
      net.rBarU ≤ sched.b u k * uavBsRate net sched.w (ΔU u k) u k := Iff.rfl

/-- Per-slot expected energy budget constraint for each UAV across the active horizon. -/
def EnergyBudgetConstraint {I U : Type*} (net : UavNetwork I U) (sched : Schedule I U) : Prop :=
  ∀ u, ∀ k ∈ Finset.Icc 1 net.K, sched.b u k * uavEnergy net sched.w u k ≤ net.eMax u

/-- Unfolding lemma for `EnergyBudgetConstraint`. -/
theorem energyBudgetConstraint_def {I U : Type*} (net : UavNetwork I U) (sched : Schedule I U) :
    EnergyBudgetConstraint net sched ↔ ∀ u, ∀ k ∈ Finset.Icc 1 net.K,
      sched.b u k * uavEnergy net sched.w u k ≤ net.eMax u := Iff.rfl

/-- Pairwise minimum-separation collision-avoidance constraint between distinct UAVs. -/
def CollisionAvoidanceConstraint {I U : Type*} (net : UavNetwork I U)
    (sched : Schedule I U) : Prop :=
  ∀ u v, u ≠ v → ∀ k ∈ Finset.Icc 1 net.K, net.dMin ≤ dist (sched.w u k) (sched.w v k)

/-- Unfolding lemma for `CollisionAvoidanceConstraint`. -/
theorem collisionAvoidanceConstraint_def {I U : Type*} (net : UavNetwork I U)
    (sched : Schedule I U) :
    CollisionAvoidanceConstraint net sched ↔ ∀ u v, u ≠ v → ∀ k ∈ Finset.Icc 1 net.K,
      net.dMin ≤ dist (sched.w u k) (sched.w v k) := Iff.rfl

/-- Probability simplex and box constraints on the association variables `a` and `b`. -/
def AssocProbConstraint {I U : Type*} [Fintype U] (net : UavNetwork I U)
    (sched : Schedule I U) : Prop :=
  (∀ i, ∀ k ≤ net.K, ∑ u : U, sched.a i u k ≤ 1) ∧
    (∀ i u, ∀ k ≤ net.K, 0 ≤ sched.a i u k ∧ sched.a i u k ≤ 1) ∧
    (∀ u, ∀ k ≤ net.K, 0 ≤ sched.b u k ∧ sched.b u k ≤ 1)

/-- Unfolding lemma for `AssocProbConstraint`. -/
theorem assocProbConstraint_def {I U : Type*} [Fintype U] (net : UavNetwork I U)
    (sched : Schedule I U) :
    AssocProbConstraint net sched ↔ (∀ i, ∀ k ≤ net.K, ∑ u : U, sched.a i u k ≤ 1) ∧
      (∀ i u, ∀ k ≤ net.K, 0 ≤ sched.a i u k ∧ sched.a i u k ≤ 1) ∧
      (∀ u, ∀ k ≤ net.K, 0 ≤ sched.b u k ∧ sched.b u k ≤ 1) := Iff.rfl

/-- Three-dimensional spatial bounding-box constraints on the UAV coordinates. -/
def BoxBoundsConstraint {I U : Type*} (net : UavNetwork I U) (sched : Schedule I U) : Prop :=
  ∀ u, ∀ k ≤ net.K,
    (net.xMin u ≤ sched.w u k 0 ∧ sched.w u k 0 ≤ net.xMax u) ∧
      (net.yMin u ≤ sched.w u k 1 ∧ sched.w u k 1 ≤ net.yMax u) ∧
      (net.zMin u ≤ sched.w u k 2 ∧ sched.w u k 2 ≤ net.zMax u)

/-- Unfolding lemma for `BoxBoundsConstraint`. -/
theorem boxBoundsConstraint_def {I U : Type*} (net : UavNetwork I U) (sched : Schedule I U) :
    BoxBoundsConstraint net sched ↔ ∀ u, ∀ k ≤ net.K,
      (net.xMin u ≤ sched.w u k 0 ∧ sched.w u k 0 ≤ net.xMax u) ∧
        (net.yMin u ≤ sched.w u k 1 ∧ sched.w u k 1 ≤ net.yMax u) ∧
        (net.zMin u ≤ sched.w u k 2 ∧ sched.w u k 2 ≤ net.zMax u) := Iff.rfl

/-- Full feasibility predicate for the joint association and trajectory optimization problem. -/
def IsFeasibleSchedule {I U : Type*} [Fintype U] (net : UavNetwork I U)
    (ΔD : I → U → ℕ → ℂ) (ΔU : U → ℕ → ℂ) (sched : Schedule I U) : Prop :=
  DeviceRateConstraint net ΔD sched ∧ UavRateConstraint net ΔU sched ∧
    EnergyBudgetConstraint net sched ∧ CollisionAvoidanceConstraint net sched ∧
    AssocProbConstraint net sched ∧ BoxBoundsConstraint net sched

/-- Unfolding lemma for `IsFeasibleSchedule`. -/
theorem isFeasibleSchedule_def {I U : Type*} [Fintype U] (net : UavNetwork I U)
    (ΔD : I → U → ℕ → ℂ) (ΔU : U → ℕ → ℂ) (sched : Schedule I U) :
    IsFeasibleSchedule net ΔD ΔU sched ↔ DeviceRateConstraint net ΔD sched ∧
      UavRateConstraint net ΔU sched ∧ EnergyBudgetConstraint net sched ∧
      CollisionAvoidanceConstraint net sched ∧ AssocProbConstraint net sched ∧
      BoxBoundsConstraint net sched := Iff.rfl

/-- Extract the device rate constraint from a feasible schedule. -/
theorem IsFeasibleSchedule.deviceRate {I U : Type*} [Fintype U] {net : UavNetwork I U}
    {ΔD : I → U → ℕ → ℂ} {ΔU : U → ℕ → ℂ} {sched : Schedule I U}
    (h : IsFeasibleSchedule net ΔD ΔU sched) : DeviceRateConstraint net ΔD sched := h.1

/-- Extract the UAV rate constraint from a feasible schedule. -/
theorem IsFeasibleSchedule.uavRate {I U : Type*} [Fintype U] {net : UavNetwork I U}
    {ΔD : I → U → ℕ → ℂ} {ΔU : U → ℕ → ℂ} {sched : Schedule I U}
    (h : IsFeasibleSchedule net ΔD ΔU sched) : UavRateConstraint net ΔU sched := h.2.1

/-- Extract the energy budget constraint from a feasible schedule. -/
theorem IsFeasibleSchedule.energyBudget {I U : Type*} [Fintype U] {net : UavNetwork I U}
    {ΔD : I → U → ℕ → ℂ} {ΔU : U → ℕ → ℂ} {sched : Schedule I U}
    (h : IsFeasibleSchedule net ΔD ΔU sched) : EnergyBudgetConstraint net sched := h.2.2.1

/-- Extract the collision avoidance constraint from a feasible schedule. -/
theorem IsFeasibleSchedule.collisionAvoidance {I U : Type*} [Fintype U] {net : UavNetwork I U}
    {ΔD : I → U → ℕ → ℂ} {ΔU : U → ℕ → ℂ} {sched : Schedule I U}
    (h : IsFeasibleSchedule net ΔD ΔU sched) : CollisionAvoidanceConstraint net sched := h.2.2.2.1

/-- Extract the association probability constraints from a feasible schedule. -/
theorem IsFeasibleSchedule.assocProb {I U : Type*} [Fintype U] {net : UavNetwork I U}
    {ΔD : I → U → ℕ → ℂ} {ΔU : U → ℕ → ℂ} {sched : Schedule I U}
    (h : IsFeasibleSchedule net ΔD ΔU sched) : AssocProbConstraint net sched := h.2.2.2.2.1

/-- Extract the 3D flight-box bounds from a feasible schedule. -/
theorem IsFeasibleSchedule.boxBounds {I U : Type*} [Fintype U] {net : UavNetwork I U}
    {ΔD : I → U → ℕ → ℂ} {ΔU : U → ℕ → ℂ} {sched : Schedule I U}
    (h : IsFeasibleSchedule net ΔD ΔU sched) : BoxBoundsConstraint net sched := h.2.2.2.2.2

/-- Nonnegativity of `expectedAoUObjective` along any feasible schedule when the age weights `T`
are nonnegative. -/
theorem expectedAoUObjective_nonneg_of_feasible {I U : Type*} [Fintype I] [Fintype U]
    {net : UavNetwork I U} {ΔD : I → U → ℕ → ℂ} {ΔU : U → ℕ → ℂ}
    {T : I → U → ℕ → ℝ} {sched : Schedule I U}
    (hT : ∀ i u k, 0 ≤ T i u k) (hfeas : IsFeasibleSchedule net ΔD ΔU sched) :
    0 ≤ expectedAoUObjective net T sched :=
  expectedAoUObjective_nonneg (fun i u k _ => hT i u (k - 1))
    (fun i u k hk => (hfeas.assocProb.2.1 i u k hk).1)
    (fun u k hk => (hfeas.assocProb.2.2 u k hk).2)

/-- Optimal expected Age-of-Updates value defined as the infimum of `expectedAoUObjective` over
all feasible schedules. -/
noncomputable def optimalExpectedAoU {I U : Type*} [Fintype I] [Fintype U]
    (net : UavNetwork I U) (ΔD : I → U → ℕ → ℂ) (ΔU : U → ℕ → ℂ)
    (T : I → U → ℕ → ℝ) : ℝ :=
  sInf (expectedAoUObjective net T '' {sched | IsFeasibleSchedule net ΔD ΔU sched})

/-- Unfolding lemma for `optimalExpectedAoU`. -/
theorem optimalExpectedAoU_def {I U : Type*} [Fintype I] [Fintype U]
    (net : UavNetwork I U) (ΔD : I → U → ℕ → ℂ) (ΔU : U → ℕ → ℂ) (T : I → U → ℕ → ℝ) :
    optimalExpectedAoU net ΔD ΔU T =
      sInf (expectedAoUObjective net T '' {sched | IsFeasibleSchedule net ΔD ΔU sched}) := rfl

/-- When age weights `T` are nonnegative, the image of feasible expected AoU values is bounded
below by `0`. -/
theorem expectedAoUObjective_bddBelow {I U : Type*} [Fintype I] [Fintype U]
    (net : UavNetwork I U) (ΔD : I → U → ℕ → ℂ) (ΔU : U → ℕ → ℂ)
    {T : I → U → ℕ → ℝ} (hT : ∀ i u k, 0 ≤ T i u k) :
    BddBelow (expectedAoUObjective net T '' {sched | IsFeasibleSchedule net ΔD ΔU sched}) :=
  ⟨0, fun _ ⟨_, hfeas, hEq⟩ => hEq ▸ expectedAoUObjective_nonneg_of_feasible hT hfeas⟩

/-- When age weights `T` are nonnegative, `optimalExpectedAoU` is nonnegative. -/
theorem optimalExpectedAoU_nonneg {I U : Type*} [Fintype I] [Fintype U]
    (net : UavNetwork I U) (ΔD : I → U → ℕ → ℂ) (ΔU : U → ℕ → ℂ)
    {T : I → U → ℕ → ℝ} (hT : ∀ i u k, 0 ≤ T i u k) :
    0 ≤ optimalExpectedAoU net ΔD ΔU T :=
  Real.sInf_nonneg fun _ ⟨_, hfeas, hEq⟩ => hEq ▸ expectedAoUObjective_nonneg_of_feasible hT hfeas

/-- For any feasible schedule and nonnegative age weights `T`, `optimalExpectedAoU` is at most
`expectedAoUObjective net T sched`. -/
theorem optimalExpectedAoU_le_of_feasible {I U : Type*} [Fintype I] [Fintype U]
    {net : UavNetwork I U} {ΔD : I → U → ℕ → ℂ} {ΔU : U → ℕ → ℂ}
    {T : I → U → ℕ → ℝ} {sched : Schedule I U}
    (hT : ∀ i u k, 0 ≤ T i u k) (hfeas : IsFeasibleSchedule net ΔD ΔU sched) :
    optimalExpectedAoU net ΔD ΔU T ≤ expectedAoUObjective net T sched :=
  csInf_le (expectedAoUObjective_bddBelow net ΔD ΔU hT) ⟨sched, hfeas, rfl⟩

end ProblemP

section FeasibilityWitness

private theorem sampleNetwork_eq :
    sampleNetwork =
      { K := 10, τ := 1, q := fun i => if i = 0 then !₂[10, 20, 0] else !₂[80, 70, 0],
        qBS := !₂[50, 50, 0], ricianFactor := 3,
        losDeviceUav := fun i u _ => if i.val = u.val then 1 else Complex.I,
        losUavBs := fun u _ => if u = 0 then 1 else -1, β₀ := 1 / 1000, σSq := 1 / 1000000,
        pDevice := fun _ _ => 1 / 10, pUav := fun _ _ => 1, bwDeviceUav := fun _ _ _ => 1,
        bwUavBs := fun _ _ => 2, pFly := fun _ => 100, pHover := fun _ => 80, speed := 15,
        rBarI := 1, rBarU := 1, eMax := fun _ => 500, dMin := 15, xMin := fun _ => 0,
        xMax := fun _ => 100, yMin := fun _ => 0, yMax := fun _ => 100, zMin := fun _ => 10,
        zMax := fun _ => 100 } := rfl

/-- Under pure-LoS Rician channels (`nlos = 0`), the benchmark parameters in `sampleNetwork`
(with `σ² = 10⁻⁶`, `β₀ = 10⁻³`, `P_i^D = 0.1`, `z_min = 10`, and `rBarI = 1`) yield device SNR
at most `3 / 4` and rate strictly below `1`, so no schedule is feasible. -/
theorem sampleNetwork_nlos_zero_infeasible (sched : Schedule (Fin 2) (Fin 2)) :
    ¬ IsFeasibleSchedule sampleNetwork (fun i u k => deviceUavChannel sampleNetwork 0 i u k)
        (fun u k => uavBsChannel sampleNetwork 0 u k) sched := by
  intro hfeas
  have hk1 : (1 : ℕ) ∈ Finset.Icc 1 sampleNetwork.K := by simp [sampleNetwork_eq]
  have hk1_le : (1 : ℕ) ≤ sampleNetwork.K := by norm_num [sampleNetwork_eq]
  have hrate := hfeas.deviceRate 0 0 1 hk1
  have ha_le : sched.a 0 0 1 ≤ 1 := (hfeas.assocProb.2.1 0 0 1 hk1_le).2
  have hz10 : (10 : ℝ) ≤ sched.w 0 1 2 := by
    simpa [sampleNetwork_eq] using (hfeas.boxBounds 0 1 hk1_le).2.2.1
  have hdist_sq_ge : (10 : ℝ) ^ 2 ≤ deviceUavDist sampleNetwork sched.w 0 0 1 ^ 2 := by
    rw [deviceUavDist_sq_eq_of_ground sampleNetwork sched.w
      (sampleNetwork_isWellPosed.ground_iot 0) 0 1]
    nlinarith [sq_nonneg (sched.w 0 1 0 - sampleNetwork.q 0 0),
      sq_nonneg (sched.w 0 1 1 - sampleNetwork.q 0 1)]
  have hchan : ‖deviceUavChannel sampleNetwork 0 0 0 1‖ ^ 2 = 3 / 4 := by
    rw [deviceUavChannel_normSq_of_nlos_zero sampleNetwork_isWellPosed rfl 0 0 1]
    norm_num [sampleNetwork_eq]
  have hsnr_le : deviceUavSnr sampleNetwork sched.w
      (deviceUavChannel sampleNetwork 0 0 0 1) 0 0 1 ≤ 3 / 4 := by
    rw [deviceUavSnr_eq_div_sq, hchan]
    have hnum : sampleNetwork.pDevice 0 1 * (3 / 4 : ℝ) * sampleNetwork.β₀ = 3 / 40000 := by
      norm_num [sampleNetwork_eq]
    have hden : (1 / 10000 : ℝ) ≤
        sampleNetwork.σSq * deviceUavDist sampleNetwork sched.w 0 0 1 ^ 2 := by
      rw [show sampleNetwork.σSq = 1 / 1000000 by norm_num [sampleNetwork_eq]]; linarith
    rw [hnum, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hsnr_nn := deviceUavSnr_nonneg sampleNetwork_isWellPosed sched.w
    (deviceUavChannel sampleNetwork 0 0 0 1) 0 0 1
  have hrate_lt : deviceUavRate sampleNetwork sched.w
      (deviceUavChannel sampleNetwork 0 0 0 1) 0 0 1 < 1 := by
    rw [deviceUavRate_def, show sampleNetwork.bwDeviceUav 0 0 1 = 1 by norm_num [sampleNetwork_eq],
      one_mul, Real.logb_lt_iff_lt_rpow one_lt_two (by linarith)]
    norm_num; linarith
  have hrate_nn := deviceUavRate_nonneg sampleNetwork_isWellPosed sched.w
    (deviceUavChannel sampleNetwork 0 0 0 1) 0 0 1
  have hprod_lt : sched.a 0 0 1 * deviceUavRate sampleNetwork sched.w
      (deviceUavChannel sampleNetwork 0 0 0 1) 0 0 1 < 1 :=
    (mul_le_mul_of_nonneg_right ha_le hrate_nn).trans_lt (by linarith)
  rw [show sampleNetwork.rBarI = 1 by norm_num [sampleNetwork_eq]] at hrate
  linarith

/-- Well-posed benchmark network obtained from `sampleNetwork` by setting the thermal noise power
to `10⁻¹⁰` (`-70 dBm`) so that pure-LoS links satisfy the unit-rate QoS threshold. -/
noncomputable def feasibleSampleNetwork : UavNetwork (Fin 2) (Fin 2) :=
  { sampleNetwork with σSq := 1 / 10000000000 }

/-- Proof that `feasibleSampleNetwork` satisfies every well-posedness condition. -/
theorem feasibleSampleNetwork_isWellPosed : feasibleSampleNetwork.IsWellPosed :=
  let h := sampleNetwork_isWellPosed
  ⟨h.K_pos, h.τ_pos, h.ricianFactor_nonneg, h.ground_iot, h.losDeviceUav_unit, h.losUavBs_unit,
    h.β₀_pos, by norm_num [feasibleSampleNetwork], h.pDevice_pos, h.pUav_pos, h.bwDeviceUav_pos,
    h.bwUavBs_pos, h.pFly_nonneg, h.pHover_nonneg, h.speed_pos, h.rBarI_nonneg, h.rBarU_nonneg,
    h.eMax_nonneg, h.dMin_nonneg, h.x_bounds, h.y_bounds, h.zMin_pos, h.z_bounds⟩

private theorem feasibleSample_stationary_isFeasible (w₀ w₁ : EuclideanSpace ℝ (Fin 3))
    (hdist : ∀ i u : Fin 2,
      deviceUavDist feasibleSampleNetwork (fun v _ => if v = 0 then w₀ else w₁) i u 1 ^ 2 ≤ 8025)
    (hbs : ∀ u : Fin 2,
      uavBsDist feasibleSampleNetwork (fun v _ => if v = 0 then w₀ else w₁) u 1 ^ 2 ≤ 2250)
    (hcoll : (15 : ℝ) ^ 2 ≤ dist w₀ w₁ ^ 2)
    (hbox₀ : (0 ≤ w₀ 0 ∧ w₀ 0 ≤ 100) ∧ (0 ≤ w₀ 1 ∧ w₀ 1 ≤ 100) ∧ (10 ≤ w₀ 2 ∧ w₀ 2 ≤ 100))
    (hbox₁ : (0 ≤ w₁ 0 ∧ w₁ 0 ≤ 100) ∧ (0 ≤ w₁ 1 ∧ w₁ 1 ≤ 100) ∧ (10 ≤ w₁ 2 ∧ w₁ 2 ≤ 100)) :
    IsFeasibleSchedule feasibleSampleNetwork
      (fun i u k => deviceUavChannel feasibleSampleNetwork 0 i u k)
      (fun u k => uavBsChannel feasibleSampleNetwork 0 u k)
      ⟨fun _ _ _ => 1 / 3, fun _ _ => 1 / 2, fun v _ => if v = 0 then w₀ else w₁⟩ := by
  let w : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 3) := fun v _ => if v = 0 then w₀ else w₁
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i u k _
    have hchan : ‖deviceUavChannel feasibleSampleNetwork 0 i u k‖ ^ 2 = 3 / 4 := by
      rw [deviceUavChannel_normSq_of_nlos_zero feasibleSampleNetwork_isWellPosed rfl i u k]
      norm_num [feasibleSampleNetwork, sampleNetwork_eq]
    have hdist_pos : 0 < deviceUavDist feasibleSampleNetwork w i u k :=
      deviceUavDist_pos_of_min_altitude feasibleSampleNetwork_isWellPosed (by
        fin_cases u
        · simpa [w, feasibleSampleNetwork, sampleNetwork_eq] using hbox₀.2.2.1
        · simpa [w, feasibleSampleNetwork, sampleNetwork_eq] using hbox₁.2.2.1)
    have hsnr_ge : (7 : ℝ) ≤ deviceUavSnr feasibleSampleNetwork w
        (deviceUavChannel feasibleSampleNetwork 0 i u k) i u k := by
      rw [deviceUavSnr_eq_div_sq, hchan,
        show feasibleSampleNetwork.pDevice i k * (3 / 4 : ℝ) * feasibleSampleNetwork.β₀ = 3 / 40000
          by norm_num [feasibleSampleNetwork, sampleNetwork_eq],
        show feasibleSampleNetwork.σSq = 1 / 10000000000 by norm_num [feasibleSampleNetwork],
        le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hdist_pos))]
      nlinarith [show deviceUavDist feasibleSampleNetwork w i u k ^ 2 ≤ 8025 by
        simpa [deviceUavDist_def, w] using hdist i u]
    have hlog_ge : (3 : ℝ) ≤ Real.logb 2 (1 + deviceUavSnr feasibleSampleNetwork w
        (deviceUavChannel feasibleSampleNetwork 0 i u k) i u k) := by
      rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith)]; norm_num; linarith
    rw [show feasibleSampleNetwork.rBarI = 1 by norm_num [feasibleSampleNetwork, sampleNetwork_eq],
      deviceUavRate_def,
      show feasibleSampleNetwork.bwDeviceUav i u k = 1 by
        norm_num [feasibleSampleNetwork, sampleNetwork_eq], one_mul]
    change 1 ≤ (1 / 3 : ℝ) * Real.logb 2 _; linarith
  · intro u k _
    have hchan : ‖uavBsChannel feasibleSampleNetwork 0 u k‖ ^ 2 = 3 / 4 := by
      rw [uavBsChannel_normSq_of_nlos_zero feasibleSampleNetwork_isWellPosed rfl u k]
      norm_num [feasibleSampleNetwork, sampleNetwork_eq]
    have hdist_pos : 0 < uavBsDist feasibleSampleNetwork w u k := by
      apply uavBsDist_pos_of_altitude_lt
      fin_cases u
      · simpa [w, feasibleSampleNetwork, sampleNetwork_eq] using
          lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10) hbox₀.2.2.1
      · simpa [w, feasibleSampleNetwork, sampleNetwork_eq] using
          lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10) hbox₁.2.2.1
    have hsnr_ge : (1 : ℝ) ≤ uavBsSnr feasibleSampleNetwork w
        (uavBsChannel feasibleSampleNetwork 0 u k) u k := by
      rw [uavBsSnr_eq_div_sq, hchan,
        show feasibleSampleNetwork.pUav u k * (3 / 4 : ℝ) * feasibleSampleNetwork.β₀ = 3 / 4000
          by norm_num [feasibleSampleNetwork, sampleNetwork_eq],
        show feasibleSampleNetwork.σSq = 1 / 10000000000 by norm_num [feasibleSampleNetwork],
        le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hdist_pos))]
      nlinarith [show uavBsDist feasibleSampleNetwork w u k ^ 2 ≤ 2250 by
        simpa [uavBsDist_def, w] using hbs u]
    have hlog_ge : (1 : ℝ) ≤ Real.logb 2 (1 + uavBsSnr feasibleSampleNetwork w
        (uavBsChannel feasibleSampleNetwork 0 u k) u k) := by
      rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith)]; norm_num; linarith
    rw [show feasibleSampleNetwork.rBarU = 1 by norm_num [feasibleSampleNetwork, sampleNetwork_eq],
      uavBsRate_def, show feasibleSampleNetwork.bwUavBs u k = 2 by
        norm_num [feasibleSampleNetwork, sampleNetwork_eq]]
    change 1 ≤ (1 / 2 : ℝ) * (2 * Real.logb 2 _); linarith
  · intro u k _; dsimp only; rw [uavEnergy_def, flightTime_def, dist_self, mul_zero]
    norm_num [feasibleSampleNetwork, sampleNetwork_eq]
  · intro u v huv k _
    rw [show feasibleSampleNetwork.dMin = 15 by norm_num [feasibleSampleNetwork, sampleNetwork_eq]]
    refine le_of_sq_le_sq ?_ dist_nonneg
    fin_cases u <;> fin_cases v
    · exact absurd rfl huv
    · simpa [w] using hcoll
    · simpa [w, dist_comm] using hcoll
    · exact absurd rfl huv
  · refine ⟨fun _ _ _ => by simp; norm_num, fun _ _ _ _ => by norm_num, fun _ _ _ => by norm_num⟩
  · intro u k _
    fin_cases u
    · simpa [w, feasibleSampleNetwork, sampleNetwork_eq] using hbox₀
    · simpa [w, feasibleSampleNetwork, sampleNetwork_eq] using hbox₁

/-- Stationary, separated, interior-probability schedule on two IoT devices and two UAVs. -/
noncomputable def feasibleSampleSchedule : Schedule (Fin 2) (Fin 2) where
  a := fun _ _ _ => 1 / 3
  b := fun _ _ => 1 / 2
  w := fun u _ => if u = 0 then !₂[15, 25, 20] else !₂[80, 70, 25]

/-- Joint intended-domain non-vacuity witness: `feasibleSampleSchedule` satisfies all six
constraints of Problem P for `feasibleSampleNetwork` under pure-LoS Rician channels. -/
theorem feasibleSampleSchedule_isFeasible :
    IsFeasibleSchedule feasibleSampleNetwork
      (fun i u k => deviceUavChannel feasibleSampleNetwork 0 i u k)
      (fun u k => uavBsChannel feasibleSampleNetwork 0 u k) feasibleSampleSchedule := by
  refine feasibleSample_stationary_isFeasible !₂[15, 25, 20] !₂[80, 70, 25] ?_ ?_ ?_ ?_ ?_
  · intro i u; rw [deviceUavDist_sq_eq_coords]
    fin_cases i <;> fin_cases u <;> simp [feasibleSampleNetwork, sampleNetwork_eq] <;> norm_num
  · intro u; rw [uavBsDist_sq_eq_coords]
    fin_cases u <;> simp [feasibleSampleNetwork, sampleNetwork_eq] <;> norm_num
  · rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]; simp [Real.dist_eq]; norm_num
  · simp; norm_num
  · simp; norm_num

/-- For any nonnegative age weights `T`, `optimalExpectedAoU` on `feasibleSampleNetwork` is
nonnegative and bounded above by `expectedAoUObjective feasibleSampleNetwork T` at
`feasibleSampleSchedule`. -/
theorem feasibleSample_optimalExpectedAoU_bounds {T : Fin 2 → Fin 2 → ℕ → ℝ}
    (hT : ∀ i u k, 0 ≤ T i u k) :
    0 ≤ optimalExpectedAoU feasibleSampleNetwork
        (fun i u k => deviceUavChannel feasibleSampleNetwork 0 i u k)
        (fun u k => uavBsChannel feasibleSampleNetwork 0 u k) T ∧
      optimalExpectedAoU feasibleSampleNetwork
        (fun i u k => deviceUavChannel feasibleSampleNetwork 0 i u k)
        (fun u k => uavBsChannel feasibleSampleNetwork 0 u k) T ≤
        expectedAoUObjective feasibleSampleNetwork T feasibleSampleSchedule :=
  ⟨optimalExpectedAoU_nonneg _ _ _ hT,
    optimalExpectedAoU_le_of_feasible hT feasibleSampleSchedule_isFeasible⟩

end FeasibilityWitness

end Papers.arxiv_2209_05370
