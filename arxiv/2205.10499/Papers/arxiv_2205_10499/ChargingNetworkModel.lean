module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixin Ye, Tongxin Li, and Steven H. Low,
   "Towards Balanced Three-phase Charging: Phase Optimization in Adaptive Charging Networks",
   arXiv:2205.10499 (v1), https://arxiv.org/abs/2205.10499. Copyright © 2022 Zixin Ye,
   Tongxin Li, and Steven H. Low, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement
   by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SecondOrderCone
public import Mathlib.Analysis.Matrix.Normed

/-!
# Adaptive Charging Network Model and Phase Optimization Existence

Formalization of Sections II and III of Zixin Ye, Tongxin Li, and Steven H. Low,
*Towards Balanced Three-phase Charging: Phase Optimization in Adaptive Charging Networks*
(`arXiv:2205.10499v1`).

We model the three-phase Adaptive Charging Network (ACN) with `N` electric vehicles (EVs) over a
discrete time horizon of `T` steps:

1. **EV profiles and presence matrix**: `ChargingNetwork` bundles the `N × 3` EV demand
   matrix `[a_i, d_i, e_i]`, charger power limit `rMax`, time step `deltaT`, transformer turns
   ratio `nRatio`, and primary/secondary line limits `c1`, `c2`, together with the binary EV
   presence indicator matrix `ChargingNetwork.presenceMatrix`.
2. **Phase selection matrices**: `IsPhaseSelection` and `phaseSelectionSet` formalize the binary
   `3 × N` phase assignment polytope `𝒳 ⊆ {0, 1}^{3 × N}` with unit column sums, equipped with an
   explicit equivalence `phaseSelectionEquiv` to `Fin N → Fin 3`, exact cardinality `3 ^ N`, and
   `S_3` row-permutation symmetry.
3. **Charging and SOCP network constraints**: `ChargingNetwork.chargerConstraint`,
   `ChargingNetwork.demandConstraint`, the Delta-to-Wye transformer phasor matrices `phi1`,
   `phi2`, `phiStack`, exact norm-squared identities, `S_3` row-permutation invariance, and
   `ChargingNetwork.networkConstraint` bridged to `ProperCone.secondOrderCone ℂ`.
4. **Phase optimization problem (P1), existence/non-uniqueness, and brute-force SOCP**: linear
   objectives `weightedChargingObj`, `chargingObj`, `quickChargeWeights`, `energyPriceObj`,
   feasible/optimal sets, compactness and convexity of fixed-phase slices, existence and
   non-uniqueness of optimal solutions (`ChargingNetwork.optimalPairs_nonempty`,
   `ChargingNetwork.optimalPairs_nontrivial`), brute-force decomposition
   `ChargingNetwork.optVal_eq_iInf_slice`, and the Caltech-parameter sample instantiation
   `caltechSampleNetwork`.

## Main declarations

- `ChargingNetwork`, `ChargingNetwork.arrivalTime`, `ChargingNetwork.duration`,
  `ChargingNetwork.energyDemand`, `ChargingNetwork.presenceMatrix`.
- `IsPhaseSelection`, `phaseSelectionSet`, `phaseSelectionEquiv`, `ncard_phaseSelectionSet`.
- `ChargingNetwork.chargerConstraint`, `ChargingNetwork.demandConstraint`,
  `ChargingNetwork.isCompact_chargerConstraint`, `ChargingNetwork.isCompact_charger_inter_demand`.
- `phasor30`, `phasorNeg90`, `phasor150`, `phi1`, `phi2`, `phiStack`, `cMaxMatrix`,
  `ChargingNetwork.networkConstraint`, `ChargingNetwork.mem_networkConstraint_iff_secondOrderCone`.
- `weightedChargingObj`, `chargingObj`, `quickChargeWeights`, `energyPriceObj`,
  `ChargingNetwork.feasiblePairs`, `ChargingNetwork.feasibleSlice`,
  `ChargingNetwork.optimalPairs`, `ChargingNetwork.optVal`.
- `ChargingNetwork.optimalPairs_nonempty`, `ChargingNetwork.optimalPairs_permRows`,
  `ChargingNetwork.optimalPairs_nontrivial`, `ChargingNetwork.optVal_eq_iInf_slice`,
  `caltechSampleNetwork`.

## Source correspondence

- `main.tex` (`arXiv:2205.10499v1`):
  - Section II: `ChargingNetwork`,
    `ChargingNetwork.presenceMatrix`, `IsPhaseSelection`, `phaseSelectionSet`,
    `ChargingNetwork.chargerConstraint`, `ChargingNetwork.demandConstraint`, `phasor30`,
    `phasorNeg90`, `phasor150`, `phi1`, `phi2`, `phiStack`, `cMaxMatrix`,
    `ChargingNetwork.networkConstraint`, `weightedChargingObj`, `chargingObj`,
    `quickChargeWeights`, `energyPriceObj`, `ChargingNetwork.feasiblePairs`,
    `ChargingNetwork.optimalPairs`, `ChargingNetwork.optVal`.
  - Section III:
    `ChargingNetwork.isCompact_feasibleSlice`, `ChargingNetwork.exists_isMinOn_feasibleSlice`,
    `ChargingNetwork.optimalPairs_nonempty`, `ChargingNetwork.optimalPairs_permRows`,
    `ChargingNetwork.optimalPairs_nontrivial`, `ChargingNetwork.optVal_eq_iInf_slice`,
    `ncard_phaseSelectionSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_10499

open scoped BigOperators Matrix

/-! ### EV charging network parameters and presence matrix -/

/-- Parameters of a three-phase Adaptive Charging Network (ACN) with `N` EVs over `T` discrete
time steps: the `N × 3` EV demand matrix `D` with rows `[a_i, d_i, e_i]`, uniform charger maximum
power `rMax`, time-step duration `deltaT`, Delta-to-Wye turns ratio `nRatio`, and secondary/primary
line power limits `c1` and `c2`. -/
@[ext]
structure ChargingNetwork (N T : ℕ) where
  /-- Matrix of EV charging profiles `[a_i, d_i, e_i]`. -/
  demandMatrix : Matrix (Fin N) (Fin 3) ℝ
  /-- Nonnegativity of all arrival times, durations, and energy demands. -/
  demandMatrix_nonneg : ∀ i k, 0 ≤ demandMatrix i k
  /-- Uniform maximum charging power rate `r_max` (kW). -/
  rMax : ℝ
  /-- Nonnegativity of the maximum charging power rate. -/
  rMax_nonneg : 0 ≤ rMax
  /-- Length `Δ_T` of each discrete time step (hours). -/
  deltaT : ℝ
  /-- Strict positivity of the time-step duration `Δ_T`. -/
  deltaT_pos : 0 < deltaT
  /-- Step-down transformer turns ratio `n_r`. -/
  nRatio : ℝ
  /-- Nonvanishing of the transformer turns ratio `n_r`. -/
  nRatio_ne_zero : nRatio ≠ 0
  /-- Secondary-side line power limit `c_1` (kW). -/
  c1 : ℝ
  /-- Nonnegativity of the secondary-side line power limit `c_1`. -/
  c1_nonneg : 0 ≤ c1
  /-- Primary-side line power limit `c_2` (kW). -/
  c2 : ℝ
  /-- Nonnegativity of the primary-side line power limit `c_2`. -/
  c2_nonneg : 0 ≤ c2

namespace ChargingNetwork

variable {N T : ℕ}

/-- Arrival time `a_i` of EV `i` in a `ChargingNetwork`. -/
def arrivalTime (net : ChargingNetwork N T) (i : Fin N) : ℝ := net.demandMatrix i 0

/-- Definitional equality for `ChargingNetwork.arrivalTime`. -/
lemma arrivalTime_def :
    arrivalTime (N := N) (T := T) = fun net i ↦ net.demandMatrix i 0 := rfl

/-- Evaluation formula for `ChargingNetwork.arrivalTime`. -/
@[simp, grind =] lemma arrivalTime_apply (net : ChargingNetwork N T) (i : Fin N) :
    net.arrivalTime i = net.demandMatrix i 0 := rfl

/-- Charging duration `d_i` of EV `i` in a `ChargingNetwork`. -/
def duration (net : ChargingNetwork N T) (i : Fin N) : ℝ := net.demandMatrix i 1

/-- Definitional equality for `ChargingNetwork.duration`. -/
lemma duration_def :
    duration (N := N) (T := T) = fun net i ↦ net.demandMatrix i 1 := rfl

/-- Evaluation formula for `ChargingNetwork.duration`. -/
@[simp, grind =] lemma duration_apply (net : ChargingNetwork N T) (i : Fin N) :
    net.duration i = net.demandMatrix i 1 := rfl

/-- Initial energy demand `e_i` of EV `i` in a `ChargingNetwork`. -/
def energyDemand (net : ChargingNetwork N T) (i : Fin N) : ℝ := net.demandMatrix i 2

/-- Definitional equality for `ChargingNetwork.energyDemand`. -/
lemma energyDemand_def :
    energyDemand (N := N) (T := T) = fun net i ↦ net.demandMatrix i 2 := rfl

/-- Evaluation formula for `ChargingNetwork.energyDemand`. -/
@[simp, grind =] lemma energyDemand_apply (net : ChargingNetwork N T) (i : Fin N) :
    net.energyDemand i = net.demandMatrix i 2 := rfl

/-- Binary EV presence matrix `E ∈ {0, 1}^{N × T}`, where `E i j = 1` iff EV `i` is connected
at time step `j + 1` (`a_i ≤ j + 1 ≤ a_i + d_i`). -/
noncomputable def presenceMatrix (net : ChargingNetwork N T) : Matrix (Fin N) (Fin T) ℝ :=
  Matrix.of fun (i : Fin N) (j : Fin T) ↦
    if net.demandMatrix i 0 ≤ ((j : ℕ) + 1 : ℝ) ∧
        ((j : ℕ) + 1 : ℝ) ≤ net.demandMatrix i 0 + net.demandMatrix i 1 then 1 else 0

/-- Definitional equality for `ChargingNetwork.presenceMatrix`. -/
lemma presenceMatrix_def (net : ChargingNetwork N T) :
    net.presenceMatrix = Matrix.of fun (i : Fin N) (j : Fin T) ↦
      if net.demandMatrix i 0 ≤ ((j : ℕ) + 1 : ℝ) ∧
          ((j : ℕ) + 1 : ℝ) ≤ net.demandMatrix i 0 + net.demandMatrix i 1 then 1 else 0 := rfl

/-- Entrywise evaluation of `ChargingNetwork.presenceMatrix`. -/
@[simp, grind =] lemma presenceMatrix_apply (net : ChargingNetwork N T) (i : Fin N) (j : Fin T) :
    net.presenceMatrix i j =
      if net.demandMatrix i 0 ≤ ((j : ℕ) + 1 : ℝ) ∧
          ((j : ℕ) + 1 : ℝ) ≤ net.demandMatrix i 0 + net.demandMatrix i 1 then 1 else 0 := rfl

/-- Every entry of `ChargingNetwork.presenceMatrix` is nonnegative. -/
theorem presenceMatrix_nonneg (net : ChargingNetwork N T) (i : Fin N) (j : Fin T) :
    0 ≤ net.presenceMatrix i j := by
  rw [presenceMatrix_apply]
  split_ifs <;> norm_num

/-- Every entry of `ChargingNetwork.presenceMatrix` is at most `1`. -/
theorem presenceMatrix_le_one (net : ChargingNetwork N T) (i : Fin N) (j : Fin T) :
    net.presenceMatrix i j ≤ 1 := by
  rw [presenceMatrix_apply]
  split_ifs <;> norm_num

/-- Every entry of `ChargingNetwork.presenceMatrix` is either `0` or `1`. -/
theorem presenceMatrix_eq_zero_or_one (net : ChargingNetwork N T) (i : Fin N) (j : Fin T) :
    net.presenceMatrix i j = 0 ∨ net.presenceMatrix i j = 1 := by
  rw [presenceMatrix_apply]
  split_ifs <;> simp

end ChargingNetwork

/-! ### Phase selection matrices and `S_3` symmetry -/

/-- Predicate characterizing valid `3 × N` binary phase selection matrices `X ∈ {0, 1}^{3 × N}`
whose columns each sum to `1`. -/
def IsPhaseSelection {N : ℕ} (X : Matrix (Fin 3) (Fin N) ℝ) : Prop :=
  (∀ m i, X m i = 0 ∨ X m i = 1) ∧ ∀ i, ∑ m : Fin 3, X m i = 1

/-- Definitional equality for `Optimization.IsPhaseSelection`. -/
lemma isPhaseSelection_def {N : ℕ} (X : Matrix (Fin 3) (Fin N) ℝ) :
    IsPhaseSelection X = ((∀ m i, X m i = 0 ∨ X m i = 1) ∧ ∀ i, ∑ m : Fin 3, X m i = 1) := rfl

/-- Characterization of `Optimization.IsPhaseSelection`. -/
@[simp, grind =] lemma isPhaseSelection_iff {N : ℕ} (X : Matrix (Fin 3) (Fin N) ℝ) :
    IsPhaseSelection X ↔ (∀ m i, X m i = 0 ∨ X m i = 1) ∧ ∀ i, ∑ m : Fin 3, X m i = 1 := .rfl

/-- Set `𝒳` of all `3 × N` phase selection matrices. -/
def phaseSelectionSet (N : ℕ) : Set (Matrix (Fin 3) (Fin N) ℝ) :=
  {X | IsPhaseSelection X}

/-- Definitional equality for `Optimization.phaseSelectionSet`. -/
lemma phaseSelectionSet_def (N : ℕ) :
    phaseSelectionSet N = {X | IsPhaseSelection X} := rfl

/-- Membership characterization for `Optimization.phaseSelectionSet`. -/
@[simp, grind =] lemma mem_phaseSelectionSet_iff {N : ℕ} (X : Matrix (Fin 3) (Fin N) ℝ) :
    X ∈ phaseSelectionSet N ↔ IsPhaseSelection X := .rfl

namespace IsPhaseSelection

variable {N : ℕ} {X : Matrix (Fin 3) (Fin N) ℝ}

/-- Every entry of a phase selection matrix is nonnegative. -/
theorem nonneg (hX : IsPhaseSelection X) (m : Fin 3) (i : Fin N) : 0 ≤ X m i := by
  rcases hX.1 m i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Every entry of a phase selection matrix is at most `1`. -/
theorem le_one (hX : IsPhaseSelection X) (m : Fin 3) (i : Fin N) : X m i ≤ 1 := by
  rcases hX.1 m i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Each EV column `i` of a phase selection matrix has a unique phase `m` with `X m i = 1`. -/
theorem existsUnique_eq_one (hX : IsPhaseSelection X) (i : Fin N) :
    ∃! m : Fin 3, X m i = 1 := by
  have hsum := hX.2 i
  have h01 := hX.1
  rcases h01 0 i with h0 | h0 <;> rcases h01 1 i with h1 | h1 <;> rcases h01 2 i with h2 | h2
  · exfalso; simp [Fin.sum_univ_three, h0, h1, h2] at hsum
  · refine ⟨2, h2, fun m hm ↦ ?_⟩; fin_cases m <;> simp_all
  · refine ⟨1, h1, fun m hm ↦ ?_⟩; fin_cases m <;> simp_all
  · exfalso; simp [Fin.sum_univ_three, h0, h1, h2] at hsum
  · refine ⟨0, h0, fun m hm ↦ ?_⟩; fin_cases m <;> simp_all
  · exfalso; simp [Fin.sum_univ_three, h0, h1, h2] at hsum
  · exfalso; simp [Fin.sum_univ_three, h0, h1, h2] at hsum
  · exfalso; simp [Fin.sum_univ_three, h0, h1, h2] at hsum

/-- Row permutations preserve `Optimization.IsPhaseSelection`. -/
theorem permRows (hX : IsPhaseSelection X) (σ : Equiv.Perm (Fin 3)) :
    IsPhaseSelection (X.submatrix σ id) := by
  refine ⟨fun m i ↦ hX.1 (σ m) i, fun i ↦ ?_⟩
  simp only [Matrix.submatrix_apply, id_eq]
  rw [Equiv.sum_comp σ (fun m ↦ X m i)]
  exact hX.2 i

end IsPhaseSelection

/-- Row permutations preserve membership in `Optimization.phaseSelectionSet`. -/
theorem permRows_mem_phaseSelectionSet {N : ℕ} {X : Matrix (Fin 3) (Fin N) ℝ}
    (hX : X ∈ phaseSelectionSet N) (σ : Equiv.Perm (Fin 3)) :
    X.submatrix σ id ∈ phaseSelectionSet N :=
  IsPhaseSelection.permRows hX σ

/-- Explicit bijection between `phaseSelectionSet N` and phase assignment functions
`Fin N → Fin 3`. -/
noncomputable def phaseSelectionEquiv (N : ℕ) :
    {X // X ∈ phaseSelectionSet N} ≃ (Fin N → Fin 3) where
  toFun X i := (X.2.existsUnique_eq_one i).choose
  invFun f :=
    ⟨Matrix.of fun m i ↦ if m = f i then 1 else 0, by
      refine ⟨fun m i ↦ ?_, fun i ↦ ?_⟩
      · by_cases hm : m = f i <;> simp [hm]
      · simp⟩
  left_inv X := by
    ext m i
    simp only [Matrix.of_apply]
    have hm := (X.2.existsUnique_eq_one i).choose_spec
    by_cases h : m = (X.2.existsUnique_eq_one i).choose
    · simp only [h, ↓reduceIte]
      exact hm.1.symm
    · simp only [h, ↓reduceIte]
      rcases X.2.1 m i with h0 | h1
      · exact h0.symm
      · exfalso; exact h (hm.2 m h1)
  right_inv f := by
    funext i
    have hf : (Matrix.of fun m i ↦ if m = f i then (1 : ℝ) else 0) ∈ phaseSelectionSet N := by
      refine ⟨fun m i ↦ ?_, fun i ↦ ?_⟩
      · by_cases hm : m = f i <;> simp [hm]
      · simp
    have huniq := (hf.existsUnique_eq_one i).choose_spec
    have hfi : (Matrix.of fun m i ↦ if m = f i then (1 : ℝ) else 0) (f i) i = 1 := by simp
    exact (huniq.2 (f i) hfi).symm

/-- Evaluation of `Optimization.phaseSelectionEquiv`: `X ((phaseSelectionEquiv N X) i) i = 1`. -/
@[simp] lemma apply_phaseSelectionEquiv (N : ℕ) (X : {X // X ∈ phaseSelectionSet N}) (i : Fin N) :
    X.1 (phaseSelectionEquiv N X i) i = 1 :=
  (X.2.existsUnique_eq_one i).choose_spec.1

/-- Evaluation of `(Optimization.phaseSelectionEquiv N).symm`: entry `(m, i)` equals `1` if
`m = f i` and `0` otherwise. -/
@[simp, grind =] lemma phaseSelectionEquiv_symm_apply (N : ℕ) (f : Fin N → Fin 3) (m : Fin 3)
    (i : Fin N) :
    ((phaseSelectionEquiv N).symm f).1 m i = if m = f i then 1 else 0 := rfl

/-- The set `phaseSelectionSet N` is finite. -/
theorem finite_phaseSelectionSet (N : ℕ) : (phaseSelectionSet N).Finite := by
  have hfin : Finite {X // X ∈ phaseSelectionSet N} :=
    Finite.of_equiv (Fin N → Fin 3) (phaseSelectionEquiv N).symm
  exact Set.finite_coe_iff.mp hfin

/-- The cardinality of `phaseSelectionSet N` is `3 ^ N`. -/
theorem ncard_phaseSelectionSet (N : ℕ) : (phaseSelectionSet N).ncard = 3 ^ N := by
  have heq : (phaseSelectionSet N).ncard = (@Set.univ (Fin N → Fin 3)).ncard :=
    Set.ncard_congr' ((phaseSelectionEquiv N).trans (Equiv.Set.univ (Fin N → Fin 3)).symm)
  rw [heq, Set.ncard_univ, Nat.card_fun, Nat.card_fin, Nat.card_fin]

/-- For `N ≥ 1`, every phase selection matrix has a row permutation distinct from itself. -/
theorem exists_permRows_ne {N : ℕ} [NeZero N] {X : Matrix (Fin 3) (Fin N) ℝ}
    (hX : X ∈ phaseSelectionSet N) :
    ∃ σ : Equiv.Perm (Fin 3), X.submatrix σ id ≠ X := by
  let i0 : Fin N := 0
  obtain ⟨m, hm, hm_uniq⟩ := hX.existsUnique_eq_one i0
  let m' : Fin 3 := if m = 0 then 1 else 0
  have hmm' : m' ≠ m := by
    dsimp [m']
    split_ifs with h
    · simp [h]
    · exact Ne.symm h
  refine ⟨Equiv.swap m m', fun heq ↦ ?_⟩
  have hval : (X.submatrix (Equiv.swap m m') id) m' i0 = X m' i0 :=
    congrArg (fun M : Matrix (Fin 3) (Fin N) ℝ ↦ M m' i0) heq
  simp only [Matrix.submatrix_apply, id_eq, Equiv.swap_apply_right] at hval
  rw [hm] at hval
  exact hmm' (hm_uniq m' hval.symm)

/-! ### Charger and energy demand constraints -/

namespace ChargingNetwork

variable {N T : ℕ}

/-- Charger rate constraint set `𝒞_r = {A ∈ ℝ^{N × T} | ∀ i j, 0 ≤ A i j ≤ r_max E_{i,j}}`. -/
def chargerConstraint (net : ChargingNetwork N T) : Set (Matrix (Fin N) (Fin T) ℝ) :=
  {A | ∀ i j, 0 ≤ A i j ∧ A i j ≤ net.rMax * net.presenceMatrix i j}

/-- Definitional equality for `ChargingNetwork.chargerConstraint`. -/
lemma chargerConstraint_def (net : ChargingNetwork N T) :
    net.chargerConstraint = {A | ∀ i j, 0 ≤ A i j ∧ A i j ≤ net.rMax * net.presenceMatrix i j} :=
  rfl

/-- Membership characterization for `ChargingNetwork.chargerConstraint`. -/
@[simp, grind =] lemma mem_chargerConstraint_iff (net : ChargingNetwork N T)
    (A : Matrix (Fin N) (Fin T) ℝ) :
    A ∈ net.chargerConstraint ↔ ∀ i j, 0 ≤ A i j ∧ A i j ≤ net.rMax * net.presenceMatrix i j :=
  .rfl

/-- Energy demand constraint set `𝒞_d = {A ∈ ℝ^{N × T} | 0 ≤ A ∧ (∑ j, A i j) Δ_T ≤ e_i}`. -/
def demandConstraint (net : ChargingNetwork N T) : Set (Matrix (Fin N) (Fin T) ℝ) :=
  {A | (∀ i j, 0 ≤ A i j) ∧ ∀ i, (∑ j, A i j) * net.deltaT ≤ net.demandMatrix i 2}

/-- Definitional equality for `ChargingNetwork.demandConstraint`. -/
lemma demandConstraint_def (net : ChargingNetwork N T) :
    net.demandConstraint =
      {A | (∀ i j, 0 ≤ A i j) ∧ ∀ i, (∑ j, A i j) * net.deltaT ≤ net.demandMatrix i 2} :=
  rfl

/-- Membership characterization for `ChargingNetwork.demandConstraint`. -/
@[simp, grind =] lemma mem_demandConstraint_iff (net : ChargingNetwork N T)
    (A : Matrix (Fin N) (Fin T) ℝ) :
    A ∈ net.demandConstraint ↔
      (∀ i j, 0 ≤ A i j) ∧ ∀ i, (∑ j, A i j) * net.deltaT ≤ net.demandMatrix i 2 :=
  .rfl

/-- The zero charging matrix satisfies `chargerConstraint`. -/
theorem zero_mem_chargerConstraint (net : ChargingNetwork N T) :
    (0 : Matrix (Fin N) (Fin T) ℝ) ∈ net.chargerConstraint := by
  intro i j
  simp only [Matrix.zero_apply, le_refl, true_and]
  exact mul_nonneg net.rMax_nonneg (net.presenceMatrix_nonneg i j)

/-- The zero charging matrix satisfies `demandConstraint`. -/
theorem zero_mem_demandConstraint (net : ChargingNetwork N T) :
    (0 : Matrix (Fin N) (Fin T) ℝ) ∈ net.demandConstraint := by
  refine ⟨fun i j ↦ by simp, fun i ↦ ?_⟩
  simp only [Matrix.zero_apply, Finset.sum_const_zero, zero_mul]
  exact net.demandMatrix_nonneg i 2

/-- `chargerConstraint` is convex. -/
theorem convex_chargerConstraint (net : ChargingNetwork N T) :
    Convex ℝ net.chargerConstraint := by
  intro A hA B hB a b ha hb hab i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rcases hA i j with ⟨hA0, hA1⟩
  rcases hB i j with ⟨hB0, hB1⟩
  refine ⟨add_nonneg (mul_nonneg ha hA0) (mul_nonneg hb hB0), ?_⟩
  calc
    a * A i j + b * B i j ≤ a * (net.rMax * net.presenceMatrix i j) +
        b * (net.rMax * net.presenceMatrix i j) :=
      add_le_add (mul_le_mul_of_nonneg_left hA1 ha) (mul_le_mul_of_nonneg_left hB1 hb)
    _ = (a + b) * (net.rMax * net.presenceMatrix i j) := by ring
    _ = net.rMax * net.presenceMatrix i j := by rw [hab, one_mul]

/-- `demandConstraint` is convex. -/
theorem convex_demandConstraint (net : ChargingNetwork N T) :
    Convex ℝ net.demandConstraint := by
  intro A hA B hB a b ha hb hab
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hA.1 i j)) (mul_nonneg hb (hB.1 i j))
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    have hstep :
        (a * ∑ j, A i j + b * ∑ j, B i j) * net.deltaT =
          a * ((∑ j, A i j) * net.deltaT) + b * ((∑ j, B i j) * net.deltaT) := by ring
    rw [hstep]
    calc
      a * ((∑ j, A i j) * net.deltaT) + b * ((∑ j, B i j) * net.deltaT) ≤
          a * net.demandMatrix i 2 + b * net.demandMatrix i 2 :=
        add_le_add (mul_le_mul_of_nonneg_left (hA.2 i) ha)
          (mul_le_mul_of_nonneg_left (hB.2 i) hb)
      _ = (a + b) * net.demandMatrix i 2 := by ring
      _ = net.demandMatrix i 2 := by rw [hab, one_mul]

/-- `chargerConstraint` is compact as a closed box in `Matrix (Fin N) (Fin T) ℝ`. -/
theorem isCompact_chargerConstraint (net : ChargingNetwork N T) :
    IsCompact net.chargerConstraint := by
  have heq : net.chargerConstraint =
      (Matrix.of (α := ℝ) (m := Fin N) (n := Fin T)) ''
        Set.univ.pi fun i ↦ Set.univ.pi fun j ↦
          Set.Icc (0 : ℝ) (net.rMax * net.presenceMatrix i j) := by
    ext A
    simp only [mem_chargerConstraint_iff, Set.mem_image, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
      true_implies]
    refine ⟨fun h ↦ ⟨fun i j ↦ A i j, h, rfl⟩, ?_⟩
    rintro ⟨B, hB, rfl⟩ i j
    exact hB i j
  rw [heq]
  have hcont : Continuous (Matrix.of (α := ℝ) (m := Fin N) (n := Fin T)) :=
    continuous_iff_continuousAt.mpr fun _ ↦ Continuous.continuousAt continuous_id
  exact (isCompact_univ_pi fun i ↦ isCompact_univ_pi fun j ↦ isCompact_Icc).image hcont

/-- `chargerConstraint` is closed. -/
theorem isClosed_chargerConstraint (net : ChargingNetwork N T) :
    IsClosed net.chargerConstraint :=
  net.isCompact_chargerConstraint.isClosed

/-- `demandConstraint` is closed. -/
theorem isClosed_demandConstraint (net : ChargingNetwork N T) :
    IsClosed net.demandConstraint := by
  have heq : net.demandConstraint =
      (⋂ (i : Fin N) (j : Fin T), {A : Matrix (Fin N) (Fin T) ℝ | 0 ≤ A i j}) ∩
      (⋂ (i : Fin N),
        {A : Matrix (Fin N) (Fin T) ℝ | (∑ j, A i j) * net.deltaT ≤ net.demandMatrix i 2}) := by
    ext A
    simp [demandConstraint]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_)
    (isClosed_iInter fun i ↦ ?_)
  · exact isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))
  · exact isClosed_le
      ((continuous_finsetSum _ fun j _ ↦ (continuous_apply j).comp (continuous_apply i)).mul
        continuous_const)
      continuous_const

/-- `chargerConstraint ∩ demandConstraint` is compact. -/
theorem isCompact_charger_inter_demand (net : ChargingNetwork N T) :
    IsCompact (net.chargerConstraint ∩ net.demandConstraint) :=
  net.isCompact_chargerConstraint.inter_right net.isClosed_demandConstraint

end ChargingNetwork

/-! ### Delta-to-Wye transformer phasors, `S_3` norm invariance, and SOC constraint -/

/-- Unit phasor `1 ∠ 30° = exp(i π / 6)`. -/
noncomputable def phasor30 : ℂ := Complex.exp (Complex.I * (Real.pi / 6))

/-- Unit phasor `1 ∠ -90° = exp(-i π / 2)`. -/
noncomputable def phasorNeg90 : ℂ := Complex.exp (Complex.I * (-(Real.pi / 2)))

/-- Unit phasor `1 ∠ 150° = exp(i 5π / 6)`. -/
noncomputable def phasor150 : ℂ := Complex.exp (Complex.I * (5 * Real.pi / 6))

/-- Real part of `phasor30` equals `√3 / 2`. -/
@[simp] lemma phasor30_re : phasor30.re = √3 / 2 := by
  rw [phasor30]
  rw [show Complex.I * (Real.pi / 6 : ℂ) = ((Real.pi / 6 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_six]

/-- Imaginary part of `phasor30` equals `1 / 2`. -/
@[simp] lemma phasor30_im : phasor30.im = 1 / 2 := by
  rw [phasor30]
  rw [show Complex.I * (Real.pi / 6 : ℂ) = ((Real.pi / 6 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_six]

/-- Real part of `phasorNeg90` equals `0`. -/
@[simp] lemma phasorNeg90_re : phasorNeg90.re = 0 := by
  rw [phasorNeg90]
  rw [show Complex.I * (-(Real.pi / 2) : ℂ) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  rw [Complex.exp_ofReal_mul_I_re]
  simp

/-- Imaginary part of `phasorNeg90` equals `-1`. -/
@[simp] lemma phasorNeg90_im : phasorNeg90.im = -1 := by
  rw [phasorNeg90]
  rw [show Complex.I * (-(Real.pi / 2) : ℂ) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  rw [Complex.exp_ofReal_mul_I_im]
  simp

/-- Real part of `phasor150` equals `-√3 / 2`. -/
@[simp] lemma phasor150_re : phasor150.re = -(√3 / 2) := by
  rw [phasor150]
  rw [show Complex.I * (5 * Real.pi / 6 : ℂ) = ((5 * Real.pi / 6 : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  rw [Complex.exp_ofReal_mul_I_re]
  have h5 : (5 * Real.pi / 6 : ℝ) = Real.pi - Real.pi / 6 := by ring
  rw [h5, Real.cos_pi_sub, Real.cos_pi_div_six]

/-- Imaginary part of `phasor150` equals `1 / 2`. -/
@[simp] lemma phasor150_im : phasor150.im = 1 / 2 := by
  rw [phasor150]
  rw [show Complex.I * (5 * Real.pi / 6 : ℂ) = ((5 * Real.pi / 6 : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  rw [Complex.exp_ofReal_mul_I_im]
  have h5 : (5 * Real.pi / 6 : ℝ) = Real.pi - Real.pi / 6 := by ring
  rw [h5, Real.sin_pi_sub, Real.sin_pi_div_six]

/-- Three-phase phasor balance: `1∠30° + 1∠-90° + 1∠150° = 0`. -/
theorem phasor30_add_phasorNeg90_add_phasor150_eq_zero :
    phasor30 + phasorNeg90 + phasor150 = 0 := by
  apply Complex.ext
  · simp
  · simp; norm_num

/-- `phasor30` has unit norm. -/
@[simp] theorem norm_phasor30 : ‖phasor30‖ = 1 := by
  rw [phasor30]
  rw [show Complex.I * (Real.pi / 6 : ℂ) = ((Real.pi / 6 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (Real.pi / 6)

/-- `phasorNeg90` has unit norm. -/
@[simp] theorem norm_phasorNeg90 : ‖phasorNeg90‖ = 1 := by
  rw [phasorNeg90]
  rw [show Complex.I * (-(Real.pi / 2) : ℂ) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-(Real.pi / 2))

/-- `phasor150` has unit norm. -/
@[simp] theorem norm_phasor150 : ‖phasor150‖ = 1 := by
  rw [phasor150]
  rw [show Complex.I * (5 * Real.pi / 6 : ℂ) = ((5 * Real.pi / 6 : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (5 * Real.pi / 6)

/-- Secondary-side Delta-to-Wye transformation matrix `Φ₁ : ℂ^{3 × 3}`. -/
noncomputable def phi1 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun r c ↦
    match r.1, c.1 with
    | 0, 0 => phasor30 | 0, 1 => 0 | 0, _ => -phasor150
    | 1, 0 => -phasor30 | 1, 1 => phasorNeg90 | 1, _ => 0
    | _, 0 => 0 | _, 1 => -phasorNeg90 | _, _ => phasor150

/-- Primary-side Delta-to-Wye transformation matrix `Φ₂ : ℂ^{3 × 3}` parameterized by the turns
ratio `n_r`. -/
noncomputable def phi2 (nRatio : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun r c ↦
    match r.1, c.1 with
    | 0, 0 => phasor30 / nRatio | 0, 1 => phasorNeg90 / nRatio | 0, _ => -2 * phasor150 / nRatio
    | 1, 0 => -2 * phasor30 / nRatio | 1, 1 => phasorNeg90 / nRatio | 1, _ => phasor150 / nRatio
    | _, 0 => phasor30 / nRatio | _, 1 => -2 * phasorNeg90 / nRatio | _, _ => phasor150 / nRatio

/-- Stacked `6 × 3` transformer transformation matrix `[Φ₁ ; Φ₂]`. -/
noncomputable def phiStack (nRatio : ℝ) : Matrix (Fin 6) (Fin 3) ℂ :=
  Matrix.of fun r c ↦
    if hr : r.1 < 3 then phi1 ⟨r.1, hr⟩ c else phi2 nRatio ⟨r.1 - 3, by omega⟩ c

/-- Definitional equality for `Optimization.phiStack`. -/
lemma phiStack_def (nRatio : ℝ) :
    phiStack nRatio = Matrix.of fun r c ↦
      if hr : r.1 < 3 then phi1 ⟨r.1, hr⟩ c else phi2 nRatio ⟨r.1 - 3, by omega⟩ c := rfl

/-- Upper-block evaluation of `Optimization.phiStack`. -/
@[simp] lemma phiStack_apply_lt {nRatio : ℝ} {r : Fin 6} (hr : r.1 < 3) (c : Fin 3) :
    phiStack nRatio r c = phi1 ⟨r.1, hr⟩ c := by
  simp [phiStack, hr]

/-- Lower-block evaluation of `Optimization.phiStack`. -/
@[simp] lemma phiStack_apply_ge {nRatio : ℝ} {r : Fin 6} (hr : ¬ r.1 < 3) (c : Fin 3) :
    phiStack nRatio r c = phi2 nRatio ⟨r.1 - 3, by omega⟩ c := by
  simp [phiStack, hr]

/-- Line-power limit matrix `C_max ∈ ℝ^{6 × T}` taking value `c_1` on rows `0, 1, 2` and `c_2`
on rows `3, 4, 5`. -/
def cMaxMatrix (c1 c2 : ℝ) (T : ℕ) : Matrix (Fin 6) (Fin T) ℝ :=
  Matrix.of fun k _ ↦ if k.1 < 3 then c1 else c2

/-- Definitional equality for `Optimization.cMaxMatrix`. -/
lemma cMaxMatrix_def (c1 c2 : ℝ) (T : ℕ) :
    cMaxMatrix c1 c2 T = Matrix.of fun k _ ↦ if k.1 < 3 then c1 else c2 := rfl

/-- Entrywise evaluation of `Optimization.cMaxMatrix`. -/
@[simp, grind =] lemma cMaxMatrix_apply (c1 c2 : ℝ) (T : ℕ) (k : Fin 6) (j : Fin T) :
    cMaxMatrix c1 c2 T k j = if k.1 < 3 then c1 else c2 := rfl

private lemma norm_sq_complex_eq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]

private lemma norm_sq_three_phasor_linear (a b c : ℝ) :
    ‖(a : ℂ) * phasor30 + (b : ℂ) * phasorNeg90 + (c : ℂ) * phasor150‖ ^ 2 =
      a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a := by
  rw [norm_sq_complex_eq_re_im]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, phasor30_re, phasor30_im, phasorNeg90_re, phasorNeg90_im,
    phasor150_re, phasor150_im, zero_mul, sub_zero, add_zero, mul_zero]
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Exact norm-squared formula for row `0` of `Φ₁ *ᵥ v` on a real three-phase vector `v`. -/
theorem norm_sq_phi1_mulVec_zero (v : Fin 3 → ℝ) :
    ‖(phi1 *ᵥ (Complex.ofReal ∘ v)) 0‖ ^ 2 = v 0 ^ 2 + v 2 ^ 2 + v 0 * v 2 := by
  have hrow : (phi1 *ᵥ (Complex.ofReal ∘ v)) 0 =
      (v 0 : ℂ) * phasor30 + ((0 : ℝ) : ℂ) * phasorNeg90 + ((-v 2 : ℝ) : ℂ) * phasor150 := by
    simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, phi1]; ring
  rw [hrow, norm_sq_three_phasor_linear]
  ring

/-- Exact norm-squared formula for row `1` of `Φ₁ *ᵥ v` on a real three-phase vector `v`. -/
theorem norm_sq_phi1_mulVec_one (v : Fin 3 → ℝ) :
    ‖(phi1 *ᵥ (Complex.ofReal ∘ v)) 1‖ ^ 2 = v 1 ^ 2 + v 0 ^ 2 + v 1 * v 0 := by
  have hrow : (phi1 *ᵥ (Complex.ofReal ∘ v)) 1 =
      ((-v 0 : ℝ) : ℂ) * phasor30 + (v 1 : ℂ) * phasorNeg90 + ((0 : ℝ) : ℂ) * phasor150 := by
    simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, phi1]; ring
  rw [hrow, norm_sq_three_phasor_linear]
  ring

/-- Exact norm-squared formula for row `2` of `Φ₁ *ᵥ v` on a real three-phase vector `v`. -/
theorem norm_sq_phi1_mulVec_two (v : Fin 3 → ℝ) :
    ‖(phi1 *ᵥ (Complex.ofReal ∘ v)) 2‖ ^ 2 = v 2 ^ 2 + v 1 ^ 2 + v 2 * v 1 := by
  have hrow : (phi1 *ᵥ (Complex.ofReal ∘ v)) 2 =
      ((0 : ℝ) : ℂ) * phasor30 + ((-v 1 : ℝ) : ℂ) * phasorNeg90 + (v 2 : ℂ) * phasor150 := by
    simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, phi1]; ring
  rw [hrow, norm_sq_three_phasor_linear]
  ring

private lemma norm_sq_phi2_aux (nRatio a b c : ℝ) :
    ‖((a / nRatio : ℝ) : ℂ) * phasor30 + ((b / nRatio : ℝ) : ℂ) * phasorNeg90 +
        ((c / nRatio : ℝ) : ℂ) * phasor150‖ ^ 2 =
      (a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a) / nRatio ^ 2 := by
  rw [norm_sq_three_phasor_linear]
  by_cases hn : nRatio = 0
  · subst hn; simp
  · field_simp [hn]

/-- Exact norm-squared formula for row `0` of `Φ₂(n_r) *ᵥ v` on a real three-phase vector `v`. -/
theorem norm_sq_phi2_mulVec_zero (nRatio : ℝ) (v : Fin 3 → ℝ) :
    ‖(phi2 nRatio *ᵥ (Complex.ofReal ∘ v)) 0‖ ^ 2 =
      (v 0 ^ 2 + v 1 ^ 2 + 4 * v 2 ^ 2 - v 0 * v 1 + 2 * v 1 * v 2 + 2 * v 2 * v 0) /
        nRatio ^ 2 := by
  have hrow : (phi2 nRatio *ᵥ (Complex.ofReal ∘ v)) 0 =
      ((v 0 / nRatio : ℝ) : ℂ) * phasor30 + ((v 1 / nRatio : ℝ) : ℂ) * phasorNeg90 +
        (((-2 * v 2) / nRatio : ℝ) : ℂ) * phasor150 := by
    simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, phi2]; ring
  rw [hrow, norm_sq_phi2_aux]
  ring

/-- Exact norm-squared formula for row `1` of `Φ₂(n_r) *ᵥ v` on a real three-phase vector `v`. -/
theorem norm_sq_phi2_mulVec_one (nRatio : ℝ) (v : Fin 3 → ℝ) :
    ‖(phi2 nRatio *ᵥ (Complex.ofReal ∘ v)) 1‖ ^ 2 =
      (4 * v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + 2 * v 0 * v 1 - v 1 * v 2 + 2 * v 2 * v 0) /
        nRatio ^ 2 := by
  have hrow : (phi2 nRatio *ᵥ (Complex.ofReal ∘ v)) 1 =
      (((-2 * v 0) / nRatio : ℝ) : ℂ) * phasor30 + ((v 1 / nRatio : ℝ) : ℂ) * phasorNeg90 +
        ((v 2 / nRatio : ℝ) : ℂ) * phasor150 := by
    simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, phi2]; ring
  rw [hrow, norm_sq_phi2_aux]
  ring

/-- Exact norm-squared formula for row `2` of `Φ₂(n_r) *ᵥ v` on a real three-phase vector `v`. -/
theorem norm_sq_phi2_mulVec_two (nRatio : ℝ) (v : Fin 3 → ℝ) :
    ‖(phi2 nRatio *ᵥ (Complex.ofReal ∘ v)) 2‖ ^ 2 =
      (v 0 ^ 2 + 4 * v 1 ^ 2 + v 2 ^ 2 + 2 * v 0 * v 1 + 2 * v 1 * v 2 - v 2 * v 0) /
        nRatio ^ 2 := by
  have hrow : (phi2 nRatio *ᵥ (Complex.ofReal ∘ v)) 2 =
      ((v 0 / nRatio : ℝ) : ℂ) * phasor30 + (((-2 * v 1) / nRatio : ℝ) : ℂ) * phasorNeg90 +
        ((v 2 / nRatio : ℝ) : ℂ) * phasor150 := by
    simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, phi2]; ring
  rw [hrow, norm_sq_phi2_aux]
  ring

private lemma norm_sq_phi1_mulVec_symm (v : Fin 3 → ℝ) (k : Fin 3) :
    ‖(phi1 *ᵥ (Complex.ofReal ∘ v)) k‖ ^ 2 =
      ((∑ j : Fin 3, v j) ^ 2 + ∑ j : Fin 3, v j ^ 2) / 2 -
        v (k + 1) * (∑ j : Fin 3, v j) := by
  fin_cases k
  · rw [show ((fun i : Fin 3 ↦ i) ⟨0, by decide⟩) = 0 from rfl, norm_sq_phi1_mulVec_zero]
    simp only [Fin.sum_univ_three, Fin.isValue]
    change v 0 ^ 2 + v 2 ^ 2 + v 0 * v 2 =
      ((v 0 + v 1 + v 2) ^ 2 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) / 2 - v 1 * (v 0 + v 1 + v 2)
    ring
  · rw [show ((fun i : Fin 3 ↦ i) ⟨1, by decide⟩) = 1 from rfl, norm_sq_phi1_mulVec_one]
    simp only [Fin.sum_univ_three, Fin.isValue]
    change v 1 ^ 2 + v 0 ^ 2 + v 1 * v 0 =
      ((v 0 + v 1 + v 2) ^ 2 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) / 2 - v 2 * (v 0 + v 1 + v 2)
    ring
  · rw [show ((fun i : Fin 3 ↦ i) ⟨2, by decide⟩) = 2 from rfl, norm_sq_phi1_mulVec_two]
    simp only [Fin.sum_univ_three, Fin.isValue]
    change v 2 ^ 2 + v 1 ^ 2 + v 2 * v 1 =
      ((v 0 + v 1 + v 2) ^ 2 + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) / 2 - v 0 * (v 0 + v 1 + v 2)
    ring

private lemma norm_sq_phi2_mulVec_symm (nRatio : ℝ) (v : Fin 3 → ℝ) (k : Fin 3) :
    ‖(phi2 nRatio *ᵥ (Complex.ofReal ∘ v)) k‖ ^ 2 =
      ((∑ j : Fin 3, v j) ^ 2 + 3 * v (k - 1) ^ 2 -
        (3 / 2 : ℝ) * (((∑ j : Fin 3, v j) - v (k - 1)) ^ 2 - ∑ j : Fin 3, v j ^ 2 +
          v (k - 1) ^ 2)) / nRatio ^ 2 := by
  fin_cases k
  · rw [show ((fun i : Fin 3 ↦ i) ⟨0, by decide⟩) = 0 from rfl, norm_sq_phi2_mulVec_zero]
    simp only [Fin.sum_univ_three, Fin.isValue]
    change (v 0 ^ 2 + v 1 ^ 2 + 4 * v 2 ^ 2 - v 0 * v 1 + 2 * v 1 * v 2 + 2 * v 2 * v 0) /
        nRatio ^ 2 =
      ((v 0 + v 1 + v 2) ^ 2 + 3 * v 2 ^ 2 -
        (3 / 2 : ℝ) * (((v 0 + v 1 + v 2) - v 2) ^ 2 - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) +
          v 2 ^ 2)) / nRatio ^ 2
    ring
  · rw [show ((fun i : Fin 3 ↦ i) ⟨1, by decide⟩) = 1 from rfl, norm_sq_phi2_mulVec_one]
    simp only [Fin.sum_univ_three, Fin.isValue]
    change (4 * v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + 2 * v 0 * v 1 - v 1 * v 2 + 2 * v 2 * v 0) /
        nRatio ^ 2 =
      ((v 0 + v 1 + v 2) ^ 2 + 3 * v 0 ^ 2 -
        (3 / 2 : ℝ) * (((v 0 + v 1 + v 2) - v 0) ^ 2 - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) +
          v 0 ^ 2)) / nRatio ^ 2
    ring
  · rw [show ((fun i : Fin 3 ↦ i) ⟨2, by decide⟩) = 2 from rfl, norm_sq_phi2_mulVec_two]
    simp only [Fin.sum_univ_three, Fin.isValue]
    change (v 0 ^ 2 + 4 * v 1 ^ 2 + v 2 ^ 2 + 2 * v 0 * v 1 + 2 * v 1 * v 2 - v 2 * v 0) /
        nRatio ^ 2 =
      ((v 0 + v 1 + v 2) ^ 2 + 3 * v 1 ^ 2 -
        (3 / 2 : ℝ) * (((v 0 + v 1 + v 2) - v 1) ^ 2 - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) +
          v 1 ^ 2)) / nRatio ^ 2
    ring

/-- `S_3` permutation invariance of secondary-side line current magnitudes: permuting the three
phase entries of `v` permutes the magnitudes `‖(Φ₁ *ᵥ v) k‖`. -/
theorem exists_norm_phi1_mulVec_comp_eq (v : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    ∃ k' : Fin 3,
      ‖(phi1 *ᵥ (Complex.ofReal ∘ (v ∘ σ))) k‖ = ‖(phi1 *ᵥ (Complex.ofReal ∘ v)) k'‖ := by
  refine ⟨σ (k + 1) - 1, ?_⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_phi1_mulVec_symm,
    norm_sq_phi1_mulVec_symm]
  have hs1 : ∑ j : Fin 3, (v ∘ σ) j = ∑ j : Fin 3, v j := Equiv.sum_comp σ v
  have hs2 : ∑ j : Fin 3, (v ∘ σ) j ^ 2 = ∑ j : Fin 3, v j ^ 2 :=
    Equiv.sum_comp σ (fun j ↦ v j ^ 2)
  rw [hs1, hs2, Function.comp_apply, sub_add_cancel]

/-- `S_3` permutation invariance of primary-side line current magnitudes: permuting the three
phase entries of `v` permutes the magnitudes `‖(Φ₂(n_r) *ᵥ v) k‖`. -/
theorem exists_norm_phi2_mulVec_comp_eq (nRatio : ℝ) (v : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3))
    (k : Fin 3) :
    ∃ k' : Fin 3,
      ‖(phi2 nRatio *ᵥ (Complex.ofReal ∘ (v ∘ σ))) k‖ =
        ‖(phi2 nRatio *ᵥ (Complex.ofReal ∘ v)) k'‖ := by
  refine ⟨σ (k - 1) + 1, ?_⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_phi2_mulVec_symm,
    norm_sq_phi2_mulVec_symm]
  have hs1 : ∑ j : Fin 3, (v ∘ σ) j = ∑ j : Fin 3, v j := Equiv.sum_comp σ v
  have hs2 : ∑ j : Fin 3, (v ∘ σ) j ^ 2 = ∑ j : Fin 3, v j ^ 2 :=
    Equiv.sum_comp σ (fun j ↦ v j ^ 2)
  rw [hs1, hs2, Function.comp_apply, add_sub_cancel_right]

namespace ChargingNetwork

variable {N T : ℕ}

/-- Line-power limit matrix `C_max` associated to a `ChargingNetwork`. -/
def cMaxMatrix (net : ChargingNetwork N T) : Matrix (Fin 6) (Fin T) ℝ :=
  Papers.arxiv_2205_10499.cMaxMatrix net.c1 net.c2 T

/-- Definitional equality for `ChargingNetwork.cMaxMatrix`. -/
lemma cMaxMatrix_def (net : ChargingNetwork N T) :
    net.cMaxMatrix = Papers.arxiv_2205_10499.cMaxMatrix net.c1 net.c2 T := rfl

/-- Entrywise evaluation of `ChargingNetwork.cMaxMatrix`. -/
@[simp, grind =] lemma cMaxMatrix_apply (net : ChargingNetwork N T) (k : Fin 6) (j : Fin T) :
    net.cMaxMatrix k j = if k.1 < 3 then net.c1 else net.c2 := rfl

/-- Second-order cone network constraint set
`𝒞_soc = {(X, A) ∈ 𝒳 × ℝ_+^{N × T} | |Φ(n_r) X A| ≤ C_max}`. -/
def networkConstraint (net : ChargingNetwork N T) :
    Set (Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin N) (Fin T) ℝ) :=
  {p | (p.1 ∈ phaseSelectionSet N ∧ ∀ i j, 0 ≤ p.2 i j) ∧
    ∀ k : Fin 6, ∀ j : Fin T,
      ‖((phiStack net.nRatio) * ((p.1 * p.2).map Complex.ofReal)) k j‖ ≤ net.cMaxMatrix k j}

/-- Definitional equality for `ChargingNetwork.networkConstraint`. -/
lemma networkConstraint_def (net : ChargingNetwork N T) :
    net.networkConstraint =
      {p | (p.1 ∈ phaseSelectionSet N ∧ ∀ i j, 0 ≤ p.2 i j) ∧
        ∀ k : Fin 6, ∀ j : Fin T,
          ‖((phiStack net.nRatio) * ((p.1 * p.2).map Complex.ofReal)) k j‖ ≤
            net.cMaxMatrix k j} := rfl

/-- Membership characterization for `ChargingNetwork.networkConstraint`. -/
@[simp, grind =] lemma mem_networkConstraint_iff (net : ChargingNetwork N T)
    (p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin N) (Fin T) ℝ) :
    p ∈ net.networkConstraint ↔
      (p.1 ∈ phaseSelectionSet N ∧ ∀ i j, 0 ≤ p.2 i j) ∧
        ∀ k : Fin 6, ∀ j : Fin T,
          ‖((phiStack net.nRatio) * ((p.1 * p.2).map Complex.ofReal)) k j‖ ≤
            net.cMaxMatrix k j := .rfl

/-- Reformulation of `ChargingNetwork.networkConstraint` via `ProperCone.secondOrderCone ℂ`. -/
theorem mem_networkConstraint_iff_secondOrderCone (net : ChargingNetwork N T)
    (p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin N) (Fin T) ℝ) :
    p ∈ net.networkConstraint ↔
      (p.1 ∈ phaseSelectionSet N ∧ ∀ i j, 0 ≤ p.2 i j) ∧
        ∀ k : Fin 6, ∀ j : Fin T,
          WithLp.toLp 2 (net.cMaxMatrix k j,
            ((phiStack net.nRatio) * ((p.1 * p.2).map Complex.ofReal)) k j) ∈
            ProperCone.secondOrderCone ℂ := by
  simp only [mem_networkConstraint_iff, ProperCone.mem_secondOrderCone_iff, WithLp.toLp_snd,
    WithLp.toLp_fst]

private lemma phiStack_mul_map_apply (nRatio : ℝ) (M : Matrix (Fin 3) (Fin T) ℝ) (k : Fin 6)
    (j : Fin T) :
    ((phiStack nRatio) * (M.map Complex.ofReal)) k j =
      if hk : k.1 < 3 then (phi1 *ᵥ (Complex.ofReal ∘ fun m ↦ M m j)) ⟨k.1, hk⟩
      else (phi2 nRatio *ᵥ (Complex.ofReal ∘ fun m ↦ M m j)) ⟨k.1 - 3, by omega⟩ := by
  by_cases hk : k.1 < 3
  · simp only [hk, ↓reduceDIte, Matrix.mul_apply, Matrix.map_apply, Matrix.mulVec_apply_eq_sum,
      Function.comp_apply, phiStack_apply_lt hk]
  · simp only [hk, ↓reduceDIte, Matrix.mul_apply, Matrix.map_apply, Matrix.mulVec_apply_eq_sum,
      Function.comp_apply, phiStack_apply_ge hk]

/-- Row permutations of `X` preserve membership in `ChargingNetwork.networkConstraint`. -/
theorem networkConstraint_permRows (net : ChargingNetwork N T)
    {X : Matrix (Fin 3) (Fin N) ℝ} {A : Matrix (Fin N) (Fin T) ℝ}
    (hp : (X, A) ∈ net.networkConstraint) (σ : Equiv.Perm (Fin 3)) :
    (X.submatrix σ id, A) ∈ net.networkConstraint := by
  rcases hp with ⟨⟨hX, hA⟩, hsoc⟩
  refine ⟨⟨permRows_mem_phaseSelectionSet hX σ, hA⟩, fun k j ↦ ?_⟩
  let v : Fin 3 → ℝ := fun m ↦ (X * A) m j
  have hvσ : (fun m ↦ ((X.submatrix σ id) * A) m j) = v ∘ σ := by
    ext m
    simp [v, Matrix.mul_apply]
  rw [phiStack_mul_map_apply, hvσ]
  by_cases hk : k.1 < 3
  · simp only [hk, ↓reduceDIte]
    obtain ⟨k', hk'⟩ := exists_norm_phi1_mulVec_comp_eq v σ ⟨k.1, hk⟩
    rw [hk']
    have hle := hsoc ⟨k'.1, by omega⟩ j
    rw [phiStack_mul_map_apply] at hle
    have hk'3 : (⟨k'.1, by omega⟩ : Fin 6).1 < 3 := k'.2
    simp only [hk'3, ↓reduceDIte] at hle
    simpa [cMaxMatrix_apply, hk, hk'3] using hle
  · simp only [hk, ↓reduceDIte]
    obtain ⟨k', hk'⟩ := exists_norm_phi2_mulVec_comp_eq net.nRatio v σ ⟨k.1 - 3, by omega⟩
    rw [hk']
    have hle := hsoc ⟨k'.1 + 3, by omega⟩ j
    rw [phiStack_mul_map_apply] at hle
    have hk'3 : ¬ (⟨k'.1 + 3, by omega⟩ : Fin 6).1 < 3 := by dsimp; omega
    simp only [hk'3, ↓reduceDIte] at hle
    have hsub : (⟨(k'.1 + 3) - 3, by omega⟩ : Fin 3) = k' := by ext; simp
    rw [hsub] at hle
    simpa [cMaxMatrix_apply, hk, hk'3] using hle

/-- For every valid phase selection matrix `X ∈ 𝒳`, `(X, 0)` satisfies `networkConstraint`. -/
theorem zero_mem_networkConstraint (net : ChargingNetwork N T)
    {X : Matrix (Fin 3) (Fin N) ℝ} (hX : X ∈ phaseSelectionSet N) :
    (X, (0 : Matrix (Fin N) (Fin T) ℝ)) ∈ net.networkConstraint := by
  refine ⟨⟨hX, fun i j ↦ by simp⟩, fun k j ↦ ?_⟩
  have hzero :
      ((phiStack net.nRatio) * ((X * (0 : Matrix (Fin N) (Fin T) ℝ)).map Complex.ofReal)) k j =
        0 := by
    simp [Matrix.mul_apply]
  rw [hzero, norm_zero, cMaxMatrix_apply]
  split_ifs
  · exact net.c1_nonneg
  · exact net.c2_nonneg

/-- For each fixed phase selection matrix `X`, the `A`-slice of `networkConstraint` is closed. -/
theorem isClosed_networkConstraint_slice (net : ChargingNetwork N T)
    (X : Matrix (Fin 3) (Fin N) ℝ) :
    IsClosed {A : Matrix (Fin N) (Fin T) ℝ | (X, A) ∈ net.networkConstraint} := by
  by_cases hX : X ∈ phaseSelectionSet N
  · have heq : {A : Matrix (Fin N) (Fin T) ℝ | (X, A) ∈ net.networkConstraint} =
        (⋂ (i : Fin N) (j : Fin T), {A : Matrix (Fin N) (Fin T) ℝ | 0 ≤ A i j}) ∩
        (⋂ (k : Fin 6) (j : Fin T),
          {A : Matrix (Fin N) (Fin T) ℝ |
            ‖((phiStack net.nRatio) * ((X * A).map Complex.ofReal)) k j‖ ≤
              net.cMaxMatrix k j}) := by
      ext A
      simp only [Set.mem_ofPred_eq, mem_networkConstraint_iff, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨hX, h.1⟩, h.2⟩⟩
    rw [heq]
    refine IsClosed.inter (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_)
      (isClosed_iInter fun k ↦ isClosed_iInter fun j ↦ ?_)
    · exact isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))
    · have hcont : Continuous fun A : Matrix (Fin N) (Fin T) ℝ ↦
          ((phiStack net.nRatio) * ((X * A).map Complex.ofReal)) k j := by
        simp only [Matrix.mul_apply, Matrix.map_apply]
        refine continuous_finsetSum _ fun m _ ↦ continuous_const.mul ?_
        refine Complex.continuous_ofReal.comp ?_
        exact continuous_finsetSum _ fun i _ ↦
          continuous_const.mul ((continuous_apply j).comp (continuous_apply i))
      exact isClosed_le hcont.norm continuous_const
  · have heq : {A : Matrix (Fin N) (Fin T) ℝ | (X, A) ∈ net.networkConstraint} = ∅ := by
      ext A
      simp only [Set.mem_ofPred_eq, mem_networkConstraint_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hX'
      exact False.elim (hX hX'.1)
    rw [heq]
    exact isClosed_empty

/-- For each fixed phase selection matrix `X`, the `A`-slice of `networkConstraint` is convex. -/
theorem convex_networkConstraint_slice (net : ChargingNetwork N T)
    (X : Matrix (Fin 3) (Fin N) ℝ) :
    Convex ℝ {A : Matrix (Fin N) (Fin T) ℝ | (X, A) ∈ net.networkConstraint} := by
  intro A hA B hB a b ha hb hab
  rcases hA with ⟨⟨hX, hA0⟩, hAsoc⟩
  rcases hB with ⟨⟨_, hB0⟩, hBsoc⟩
  refine ⟨⟨hX, fun i j ↦ ?_⟩, fun k j ↦ ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hA0 i j)) (mul_nonneg hb (hB0 i j))
  · have hlin :
        ((phiStack net.nRatio) * ((X * (a • A + b • B)).map Complex.ofReal)) k j =
          (a : ℂ) * ((phiStack net.nRatio) * ((X * A).map Complex.ofReal)) k j +
            (b : ℂ) * ((phiStack net.nRatio) * ((X * B).map Complex.ofReal)) k j := by
      simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]
      congr 1 <;> rw [Finset.mul_sum] <;> refine Finset.sum_congr rfl fun m _ ↦ ?_ <;>
        simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum] <;>
        refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> ring
    rw [hlin]
    calc
      ‖(a : ℂ) * ((phiStack net.nRatio) * ((X * A).map Complex.ofReal)) k j +
          (b : ℂ) * ((phiStack net.nRatio) * ((X * B).map Complex.ofReal)) k j‖ ≤
          ‖(a : ℂ) * ((phiStack net.nRatio) * ((X * A).map Complex.ofReal)) k j‖ +
            ‖(b : ℂ) * ((phiStack net.nRatio) * ((X * B).map Complex.ofReal)) k j‖ :=
        norm_add_le _ _
      _ = a * ‖((phiStack net.nRatio) * ((X * A).map Complex.ofReal)) k j‖ +
          b * ‖((phiStack net.nRatio) * ((X * B).map Complex.ofReal)) k j‖ := by
        simp [Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * net.cMaxMatrix k j + b * net.cMaxMatrix k j :=
        add_le_add (mul_le_mul_of_nonneg_left (hAsoc k j) ha)
          (mul_le_mul_of_nonneg_left (hBsoc k j) hb)
      _ = net.cMaxMatrix k j := by
        calc
          a * net.cMaxMatrix k j + b * net.cMaxMatrix k j = (a + b) * net.cMaxMatrix k j := by ring
          _ = net.cMaxMatrix k j := by rw [hab, one_mul]

end ChargingNetwork

/-! ### Objectives, Problem (P1), Theorem 1, and brute-force SOCP equivalence -/

/-- Linearly parameterized charging objective `f_w(A) = -∑ i, (A *ᵥ w) i`. -/
def weightedChargingObj {N T : ℕ} (w : Fin T → ℝ) (A : Matrix (Fin N) (Fin T) ℝ) : ℝ :=
  -∑ i : Fin N, (A *ᵥ w) i

/-- Definitional equality for `Optimization.weightedChargingObj`. -/
lemma weightedChargingObj_def {N T : ℕ} (w : Fin T → ℝ) :
    weightedChargingObj (N := N) w = fun A ↦ -∑ i : Fin N, (A *ᵥ w) i := rfl

/-- Evaluation formula for `Optimization.weightedChargingObj`. -/
@[simp, grind =] lemma weightedChargingObj_apply {N T : ℕ} (w : Fin T → ℝ)
    (A : Matrix (Fin N) (Fin T) ℝ) :
    weightedChargingObj w A = -∑ i : Fin N, (A *ᵥ w) i := rfl

/-- Continuity of `Optimization.weightedChargingObj w`. -/
@[fun_prop] theorem continuous_weightedChargingObj {N T : ℕ} (w : Fin T → ℝ) :
    Continuous (weightedChargingObj (N := N) w) := by
  rw [weightedChargingObj_def]
  refine Continuous.neg (continuous_finsetSum _ fun i _ ↦ ?_)
  simp only [Matrix.mulVec_apply_eq_sum]
  exact continuous_finsetSum _ fun j _ ↦ (continuous_apply_apply i j).mul continuous_const

/-- Power aggregation objective `f_1(A) = -∑ i, ∑ j, A i j`. -/
def chargingObj {N T : ℕ} (A : Matrix (Fin N) (Fin T) ℝ) : ℝ :=
  weightedChargingObj (fun _ ↦ 1) A

/-- Definitional equality for `Optimization.chargingObj`. -/
lemma chargingObj_def {N T : ℕ} :
    chargingObj (N := N) (T := T) = weightedChargingObj (fun _ ↦ 1) := rfl

/-- Evaluation formula for `Optimization.chargingObj`. -/
@[simp, grind =] lemma chargingObj_apply {N T : ℕ} (A : Matrix (Fin N) (Fin T) ℝ) :
    chargingObj A = -∑ i : Fin N, ∑ j : Fin T, A i j := by
  simp [chargingObj, Matrix.mulVec_apply_eq_sum]

/-- Continuity of `Optimization.chargingObj`. -/
@[fun_prop] theorem continuous_chargingObj {N T : ℕ} :
    Continuous (chargingObj (N := N) (T := T)) :=
  continuous_weightedChargingObj (N := N) (fun _ ↦ 1)

/-- Quick-charge weights `w_j = T - j` (1-indexed `T - (j + 1) + 1`) favoring earlier charging. -/
def quickChargeWeights (T : ℕ) : Fin T → ℝ := fun j ↦ ((T - j.1 : ℕ) : ℝ)

/-- Quick-charge weights are strictly positive on `Fin T`. -/
theorem quickChargeWeights_pos (T : ℕ) (j : Fin T) : 0 < quickChargeWeights T j := by
  dsimp [quickChargeWeights]
  exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt j.2)

/-- Quick-charge weights are strictly antitone on `Fin T`. -/
theorem strictAnti_quickChargeWeights (T : ℕ) : StrictAnti (quickChargeWeights T) := by
  intro j k hjk
  dsimp [quickChargeWeights]
  exact Nat.cast_lt.mpr (Nat.sub_lt_sub_left j.2 hjk)

/-- Electricity price objective `f_p(A) * Δ_T` for a price vector `p : Fin T → ℝ`. -/
def energyPriceObj {N T : ℕ} (p : Fin T → ℝ) (deltaT : ℝ) (A : Matrix (Fin N) (Fin T) ℝ) : ℝ :=
  weightedChargingObj p A * deltaT

/-- Definitional equality for `Optimization.energyPriceObj`. -/
lemma energyPriceObj_def {N T : ℕ} (p : Fin T → ℝ) (deltaT : ℝ) :
    energyPriceObj (N := N) p deltaT = fun A ↦ weightedChargingObj p A * deltaT := rfl

/-- Evaluation formula for `Optimization.energyPriceObj`. -/
@[simp, grind =] lemma energyPriceObj_apply {N T : ℕ} (p : Fin T → ℝ) (deltaT : ℝ)
    (A : Matrix (Fin N) (Fin T) ℝ) :
    energyPriceObj p deltaT A = weightedChargingObj p A * deltaT := rfl

namespace ChargingNetwork

variable {N T : ℕ}

/-- Feasible set `𝒮` of pairs `(X, A)` satisfying constraints (9b)–(9d) of Problem (P1). -/
def feasiblePairs (net : ChargingNetwork N T) :
    Set (Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin N) (Fin T) ℝ) :=
  {p | p.1 ∈ phaseSelectionSet N ∧
    p.2 ∈ net.chargerConstraint ∩ net.demandConstraint ∧
    p ∈ net.networkConstraint}

/-- Definitional equality for `ChargingNetwork.feasiblePairs`. -/
lemma feasiblePairs_def (net : ChargingNetwork N T) :
    net.feasiblePairs = {p | p.1 ∈ phaseSelectionSet N ∧
      p.2 ∈ net.chargerConstraint ∩ net.demandConstraint ∧
      p ∈ net.networkConstraint} := rfl

/-- Membership characterization for `ChargingNetwork.feasiblePairs`. -/
@[simp, grind =] lemma mem_feasiblePairs_iff (net : ChargingNetwork N T)
    (p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin N) (Fin T) ℝ) :
    p ∈ net.feasiblePairs ↔
      p.1 ∈ phaseSelectionSet N ∧
      p.2 ∈ net.chargerConstraint ∩ net.demandConstraint ∧
      p ∈ net.networkConstraint := .rfl

/-- Fixed-phase feasible slice `𝒜(X)` for `SOCP(X)`. -/
def feasibleSlice (net : ChargingNetwork N T) (X : Matrix (Fin 3) (Fin N) ℝ) :
    Set (Matrix (Fin N) (Fin T) ℝ) :=
  {A | (X, A) ∈ net.feasiblePairs}

/-- Definitional equality for `ChargingNetwork.feasibleSlice`. -/
lemma feasibleSlice_def (net : ChargingNetwork N T) (X : Matrix (Fin 3) (Fin N) ℝ) :
    net.feasibleSlice X = {A | (X, A) ∈ net.feasiblePairs} := rfl

/-- Membership characterization for `ChargingNetwork.feasibleSlice`. -/
@[simp, grind =] lemma mem_feasibleSlice_iff (net : ChargingNetwork N T)
    (X : Matrix (Fin 3) (Fin N) ℝ) (A : Matrix (Fin N) (Fin T) ℝ) :
    A ∈ net.feasibleSlice X ↔ (X, A) ∈ net.feasiblePairs := .rfl

/-- Optimal value `p₁*` of Problem (P1). -/
noncomputable def optVal (net : ChargingNetwork N T) : ℝ :=
  sInf (chargingObj '' (Prod.snd '' net.feasiblePairs))

/-- Definitional equality for `ChargingNetwork.optVal`. -/
lemma optVal_def (net : ChargingNetwork N T) :
    net.optVal = sInf (chargingObj '' (Prod.snd '' net.feasiblePairs)) := rfl

/-- Set `𝒮*` of optimal solutions `(X*, A*)` to Problem (P1). -/
def optimalPairs (net : ChargingNetwork N T) :
    Set (Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin N) (Fin T) ℝ) :=
  {p ∈ net.feasiblePairs | IsMinOn (fun q ↦ chargingObj q.2) net.feasiblePairs p}

/-- Set `𝒳*` of optimal phase selection matrices. -/
def optimalPhaseMatrices (net : ChargingNetwork N T) : Set (Matrix (Fin 3) (Fin N) ℝ) :=
  Prod.fst '' net.optimalPairs

/-- Definitional equality for `ChargingNetwork.optimalPhaseMatrices`. -/
lemma optimalPhaseMatrices_def (net : ChargingNetwork N T) :
    net.optimalPhaseMatrices = Prod.fst '' net.optimalPairs := rfl

/-- Membership characterization for `ChargingNetwork.optimalPhaseMatrices`. -/
@[simp, grind =] lemma mem_optimalPhaseMatrices_iff (net : ChargingNetwork N T)
    (X : Matrix (Fin 3) (Fin N) ℝ) :
    X ∈ net.optimalPhaseMatrices ↔ ∃ A : Matrix (Fin N) (Fin T) ℝ, (X, A) ∈ net.optimalPairs := by
  simp only [optimalPhaseMatrices_def, Set.mem_image, Prod.exists, exists_and_right,
    exists_eq_right]

/-- Set `𝒜*` of optimal charging matrices. -/
def optimalChargingMatrices (net : ChargingNetwork N T) : Set (Matrix (Fin N) (Fin T) ℝ) :=
  Prod.snd '' net.optimalPairs

/-- Definitional equality for `ChargingNetwork.optimalChargingMatrices`. -/
lemma optimalChargingMatrices_def (net : ChargingNetwork N T) :
    net.optimalChargingMatrices = Prod.snd '' net.optimalPairs := rfl

/-- Membership characterization for `ChargingNetwork.optimalChargingMatrices`. -/
@[simp, grind =] lemma mem_optimalChargingMatrices_iff (net : ChargingNetwork N T)
    (A : Matrix (Fin N) (Fin T) ℝ) :
    A ∈ net.optimalChargingMatrices ↔
      ∃ X : Matrix (Fin 3) (Fin N) ℝ, (X, A) ∈ net.optimalPairs := by
  simp only [optimalChargingMatrices_def, Set.mem_image, Prod.exists, exists_eq_right]

/-- Membership characterization for `ChargingNetwork.optimalPairs`. -/
@[simp, grind =] lemma mem_optimalPairs_iff (net : ChargingNetwork N T)
    (p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin N) (Fin T) ℝ) :
    p ∈ net.optimalPairs ↔
      p ∈ net.feasiblePairs ∧ IsMinOn (fun q ↦ chargingObj q.2) net.feasiblePairs p := .rfl

/-- Every fixed-phase slice `𝒜(X)` is compact. -/
theorem isCompact_feasibleSlice (net : ChargingNetwork N T) (X : Matrix (Fin 3) (Fin N) ℝ) :
    IsCompact (net.feasibleSlice X) := by
  by_cases hX : X ∈ phaseSelectionSet N
  · have heq : net.feasibleSlice X =
        (net.chargerConstraint ∩ net.demandConstraint) ∩
          {A : Matrix (Fin N) (Fin T) ℝ | (X, A) ∈ net.networkConstraint} := by
      ext A
      simp only [feasibleSlice, feasiblePairs, Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun h ↦ ⟨hX, h.1, h.2⟩⟩
    rw [heq]
    exact net.isCompact_charger_inter_demand.inter_right (net.isClosed_networkConstraint_slice X)
  · have heq : net.feasibleSlice X = ∅ := by
      ext A
      simp only [feasibleSlice, feasiblePairs, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hX'
      exact False.elim (hX hX')
    rw [heq]
    exact isCompact_empty

/-- For every valid phase selection matrix `X ∈ 𝒳`, the slice `𝒜(X)` is nonempty (containing
`0`). -/
theorem feasibleSlice_nonempty (net : ChargingNetwork N T)
    {X : Matrix (Fin 3) (Fin N) ℝ} (hX : X ∈ phaseSelectionSet N) :
    (net.feasibleSlice X).Nonempty :=
  ⟨0, hX, ⟨net.zero_mem_chargerConstraint, net.zero_mem_demandConstraint⟩,
    net.zero_mem_networkConstraint hX⟩

/-- Every fixed-phase slice `𝒜(X)` is convex. -/
theorem convex_feasibleSlice (net : ChargingNetwork N T) (X : Matrix (Fin 3) (Fin N) ℝ) :
    Convex ℝ (net.feasibleSlice X) := by
  by_cases hX : X ∈ phaseSelectionSet N
  · have heq : net.feasibleSlice X =
        (net.chargerConstraint ∩ net.demandConstraint) ∩
          {A : Matrix (Fin N) (Fin T) ℝ | (X, A) ∈ net.networkConstraint} := by
      ext A
      simp only [feasibleSlice, feasiblePairs, Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun h ↦ ⟨hX, h.1, h.2⟩⟩
    rw [heq]
    exact (net.convex_chargerConstraint.inter net.convex_demandConstraint).inter
      (net.convex_networkConstraint_slice X)
  · have heq : net.feasibleSlice X = ∅ := by
      ext A
      simp only [feasibleSlice, feasiblePairs, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hX'
      exact False.elim (hX hX')
    rw [heq]
    exact convex_empty

/-- Every fixed-phase subproblem `SOCP(X)` (`X ∈ 𝒳`) attains its minimum on `𝒜(X)` by the
Weierstrass extreme value theorem. -/
theorem exists_isMinOn_feasibleSlice (net : ChargingNetwork N T)
    {X : Matrix (Fin 3) (Fin N) ℝ} (hX : X ∈ phaseSelectionSet N) :
    ∃ A ∈ net.feasibleSlice X, IsMinOn chargingObj (net.feasibleSlice X) A :=
  (net.isCompact_feasibleSlice X).exists_isMinOn (net.feasibleSlice_nonempty hX)
    continuous_chargingObj.continuousOn

/-- Any optimal pair `(X*, A*) ∈ 𝒮*` attains `net.optVal`. -/
theorem optVal_eq_chargingObj_of_mem_optimalPairs (net : ChargingNetwork N T)
    {p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin N) (Fin T) ℝ} (hp : p ∈ net.optimalPairs) :
    net.optVal = chargingObj p.2 := by
  rw [optVal_def]
  apply le_antisymm
  · apply csInf_le
    · refine ⟨chargingObj p.2, ?_⟩
      rintro y ⟨A, ⟨q, hq, rfl⟩, rfl⟩
      exact hp.2 hq
    · exact ⟨p.2, ⟨p, hp.1, rfl⟩, rfl⟩
  · apply le_csInf
    · exact ⟨chargingObj p.2, p.2, ⟨p, hp.1, rfl⟩, rfl⟩
    · rintro y ⟨A, ⟨q, hq, rfl⟩, rfl⟩
      exact hp.2 hq

/-- Existence of an optimal solution: the optimal solution set `𝒮*` of Problem (P1) is nonempty. -/
theorem optimalPairs_nonempty (net : ChargingNetwork N T) : net.optimalPairs.Nonempty := by
  classical
  have hfin := finite_phaseSelectionSet N
  have hne_X : hfin.toFinset.Nonempty :=
    ⟨((phaseSelectionEquiv N).symm (fun _ ↦ 0)).1,
      hfin.mem_toFinset.mpr ((phaseSelectionEquiv N).symm (fun _ ↦ 0)).2⟩
  choose A_opt hA_mem hA_min using
    fun X : {X // X ∈ phaseSelectionSet N} ↦ net.exists_isMinOn_feasibleSlice X.2
  let g : Matrix (Fin 3) (Fin N) ℝ → ℝ := fun X ↦
    if hX : X ∈ phaseSelectionSet N then chargingObj (A_opt ⟨X, hX⟩) else 0
  obtain ⟨X_star, hX_star_mem, hX_star_min⟩ := hfin.toFinset.exists_min_image g hne_X
  have hX_star : X_star ∈ phaseSelectionSet N := hfin.mem_toFinset.mp hX_star_mem
  refine ⟨(X_star, A_opt ⟨X_star, hX_star⟩), hA_mem ⟨X_star, hX_star⟩, fun q hq ↦ ?_⟩
  have hqX : q.1 ∈ phaseSelectionSet N := hq.1
  have hmin1 : chargingObj (A_opt ⟨q.1, hqX⟩) ≤ chargingObj q.2 := hA_min ⟨q.1, hqX⟩ hq
  have hmin2 := hX_star_min q.1 (hfin.mem_toFinset.mpr hqX)
  dsimp [g] at hmin2
  simp only [hX_star, hqX, ↓reduceDIte] at hmin2
  exact hmin2.trans hmin1

/-- Row permutations of `X*` preserve membership in `𝒮*` (`optimalPairs`). -/
theorem optimalPairs_permRows (net : ChargingNetwork N T)
    {X : Matrix (Fin 3) (Fin N) ℝ} {A : Matrix (Fin N) (Fin T) ℝ}
    (hp : (X, A) ∈ net.optimalPairs) (σ : Equiv.Perm (Fin 3)) :
    (X.submatrix σ id, A) ∈ net.optimalPairs := by
  refine ⟨⟨permRows_mem_phaseSelectionSet hp.1.1 σ, hp.1.2.1,
    net.networkConstraint_permRows hp.1.2.2 σ⟩, fun q hq ↦ ?_⟩
  exact hp.2 hq

/-- Non-uniqueness of optimal solutions: for `N ≥ 1`, the optimal solution set `𝒮*` of Problem
(P1) is nontrivial (not a singleton). -/
theorem optimalPairs_nontrivial [NeZero N] (net : ChargingNetwork N T) :
    net.optimalPairs.Nontrivial := by
  obtain ⟨⟨X, A⟩, hp⟩ := net.optimalPairs_nonempty
  obtain ⟨σ, hσ⟩ := exists_permRows_ne hp.1.1
  refine ⟨(X, A), hp, (X.submatrix σ id, A), net.optimalPairs_permRows hp σ, ?_⟩
  intro heq
  exact hσ (congrArg Prod.fst heq).symm

/-- **Brute-force SOCP decomposition**: the optimal value of Problem (P1) equals the minimum
over all phase selection matrices `X ∈ 𝒳` of the optimal value of `SOCP(X)`. -/
theorem optVal_eq_iInf_slice (net : ChargingNetwork N T) :
    net.optVal =
      ⨅ X : {X // X ∈ phaseSelectionSet N}, sInf (chargingObj '' net.feasibleSlice X.1) := by
  classical
  have : Nonempty {X // X ∈ phaseSelectionSet N} :=
    ⟨(phaseSelectionEquiv N).symm (fun _ ↦ 0)⟩
  have : Finite {X // X ∈ phaseSelectionSet N} := finite_phaseSelectionSet N
  obtain ⟨⟨X_star, A_star⟩, hopt⟩ := net.optimalPairs_nonempty
  rw [net.optVal_eq_chargingObj_of_mem_optimalPairs hopt]
  apply le_antisymm
  · apply le_ciInf
    intro X
    obtain ⟨A_X, hA_X_mem, hA_X_min⟩ := net.exists_isMinOn_feasibleSlice X.2
    have hsInf : sInf (chargingObj '' net.feasibleSlice X.1) = chargingObj A_X := by
      apply le_antisymm
      · exact csInf_le ⟨chargingObj A_X, by rintro _ ⟨A, hA, rfl⟩; exact hA_X_min hA⟩
          ⟨A_X, hA_X_mem, rfl⟩
      · exact le_csInf ⟨chargingObj A_X, A_X, hA_X_mem, rfl⟩
          (by rintro _ ⟨A, hA, rfl⟩; exact hA_X_min hA)
    rw [hsInf]
    exact hopt.2 hA_X_mem
  · refine ciInf_le_of_le (Set.Finite.bddBelow (Set.finite_range _)) ⟨X_star, hopt.1.1⟩ ?_
    exact csInf_le ⟨chargingObj A_star, by rintro _ ⟨A, hA, rfl⟩; exact hopt.2 hA⟩
      ⟨A_star, hopt.1, rfl⟩

end ChargingNetwork

/-! ### Concrete Caltech ACN sample instantiation -/

/-- Sample `5 × 3` EV demand matrix `[a_i, d_i, e_i]` with positive arrival times, durations, and
energy demands. -/
noncomputable def caltechSampleDemand : Matrix (Fin 5) (Fin 3) ℝ :=
  Matrix.of fun i k ↦
    match i.1, k.1 with
    | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3 / 2
    | 1, 0 => 1 | 1, 1 => 3 | 1, 2 => 2
    | 2, 0 => 2 | 2, 1 => 2 | 2, 2 => 1
    | 3, 0 => 1 | 3, 1 => 1 | 3, 2 => 1 / 2
    | _, 0 => 2 | _, 1 => 1 | _, _ => 6 / 5

/-- Nonnegativity of `Optimization.caltechSampleDemand`. -/
lemma caltechSampleDemand_nonneg (i : Fin 5) (k : Fin 3) : 0 ≤ caltechSampleDemand i k := by
  fin_cases i <;> fin_cases k <;> simp [caltechSampleDemand] <;> norm_num

/-- Concrete `ChargingNetwork 5 3` instantiated with realistic Caltech ACN parameters
(`rMax = 3`, `deltaT = 1 / 5`, `nRatio = 4`, `c1 = 20`, `c2 = 20`). -/
noncomputable def caltechSampleNetwork : ChargingNetwork 5 3 where
  demandMatrix := caltechSampleDemand
  demandMatrix_nonneg := caltechSampleDemand_nonneg
  rMax := 3
  rMax_nonneg := by norm_num
  deltaT := 1 / 5
  deltaT_pos := by norm_num
  nRatio := 4
  nRatio_ne_zero := by norm_num
  c1 := 20
  c1_nonneg := by norm_num
  c2 := 20
  c2_nonneg := by norm_num

/-- `caltechSampleNetwork` has a nonempty optimal solution set. -/
theorem caltechSampleNetwork_optimalPairs_nonempty :
    caltechSampleNetwork.optimalPairs.Nonempty :=
  caltechSampleNetwork.optimalPairs_nonempty

/-- `caltechSampleNetwork` has a nontrivial (non-singleton) optimal solution set. -/
theorem caltechSampleNetwork_optimalPairs_nontrivial :
    caltechSampleNetwork.optimalPairs.Nontrivial :=
  caltechSampleNetwork.optimalPairs_nontrivial

/-- `caltechSampleNetwork` admits nonzero feasible charging, so its optimal value is strictly
negative. -/
theorem caltechSampleNetwork_optVal_lt_zero : caltechSampleNetwork.optVal < 0 := by
  let X0 : Matrix (Fin 3) (Fin 5) ℝ := ((phaseSelectionEquiv 5).symm (fun _ ↦ 0)).1
  have hX0 : X0 ∈ phaseSelectionSet 5 := ((phaseSelectionEquiv 5).symm (fun _ ↦ 0)).2
  let A0 : Matrix (Fin 5) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  have hA0_cr : A0 ∈ caltechSampleNetwork.chargerConstraint := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [A0, ChargingNetwork.presenceMatrix_apply, caltechSampleNetwork, caltechSampleDemand] <;>
      norm_num
  have hA0_cd : A0 ∈ caltechSampleNetwork.demandConstraint := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [A0]
    · fin_cases i <;>
        simp [A0, caltechSampleNetwork, caltechSampleDemand] <;>
        norm_num
  have hA0_soc : (X0, A0) ∈ caltechSampleNetwork.networkConstraint := by
    refine ⟨⟨hX0, fun i j ↦ (hA0_cr i j).1⟩, fun k j ↦ ?_⟩
    have hv : (fun m : Fin 3 ↦ (X0 * A0) m j) =
        fun m : Fin 3 ↦ if m = 0 ∧ j = 0 then 1 else 0 := by
      ext m
      fin_cases m <;> fin_cases j <;> simp [X0, A0, Matrix.mul_apply]
    rw [ChargingNetwork.phiStack_mul_map_apply, hv]
    have hc1 : (0 : ℝ) ≤ caltechSampleNetwork.c1 := caltechSampleNetwork.c1_nonneg
    have hc2 : (0 : ℝ) ≤ caltechSampleNetwork.c2 := caltechSampleNetwork.c2_nonneg
    by_cases hk : k.1 < 3
    · simp only [hk, ↓reduceDIte, ChargingNetwork.cMaxMatrix_apply, ↓reduceIte]
      rw [← sq_le_sq₀ (norm_nonneg _) hc1]
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk' with rfl | rfl | rfl
      · change ‖(phi1 *ᵥ (Complex.ofReal ∘ fun m : Fin 3 ↦
            if m = 0 ∧ j = 0 then (1 : ℝ) else 0)) 0‖ ^ 2 ≤ caltechSampleNetwork.c1 ^ 2
        rw [norm_sq_phi1_mulVec_zero]; fin_cases j <;> simp [caltechSampleNetwork]
      · change ‖(phi1 *ᵥ (Complex.ofReal ∘ fun m : Fin 3 ↦
            if m = 0 ∧ j = 0 then (1 : ℝ) else 0)) 1‖ ^ 2 ≤ caltechSampleNetwork.c1 ^ 2
        rw [norm_sq_phi1_mulVec_one]; fin_cases j <;> simp [caltechSampleNetwork]
      · change ‖(phi1 *ᵥ (Complex.ofReal ∘ fun m : Fin 3 ↦
            if m = 0 ∧ j = 0 then (1 : ℝ) else 0)) 2‖ ^ 2 ≤ caltechSampleNetwork.c1 ^ 2
        rw [norm_sq_phi1_mulVec_two]; fin_cases j <;> simp [caltechSampleNetwork]
    · have hcmax : caltechSampleNetwork.cMaxMatrix k j = caltechSampleNetwork.c2 := by
        simp [ChargingNetwork.cMaxMatrix_apply, hk]
      simp only [hk, ↓reduceDIte]
      rw [hcmax, ← sq_le_sq₀ (norm_nonneg _) hc2]
      have hk' : k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases hk' with rfl | rfl | rfl
      · change ‖(phi2 caltechSampleNetwork.nRatio *ᵥ (Complex.ofReal ∘ fun m : Fin 3 ↦
            if m = 0 ∧ j = 0 then (1 : ℝ) else 0)) 0‖ ^ 2 ≤ caltechSampleNetwork.c2 ^ 2
        rw [norm_sq_phi2_mulVec_zero]; fin_cases j <;> simp [caltechSampleNetwork]; norm_num
      · change ‖(phi2 caltechSampleNetwork.nRatio *ᵥ (Complex.ofReal ∘ fun m : Fin 3 ↦
            if m = 0 ∧ j = 0 then (1 : ℝ) else 0)) 1‖ ^ 2 ≤ caltechSampleNetwork.c2 ^ 2
        rw [norm_sq_phi2_mulVec_one]; fin_cases j <;> simp [caltechSampleNetwork]; norm_num
      · change ‖(phi2 caltechSampleNetwork.nRatio *ᵥ (Complex.ofReal ∘ fun m : Fin 3 ↦
            if m = 0 ∧ j = 0 then (1 : ℝ) else 0)) 2‖ ^ 2 ≤ caltechSampleNetwork.c2 ^ 2
        rw [norm_sq_phi2_mulVec_two]; fin_cases j <;> simp [caltechSampleNetwork]; norm_num
  have hfeas : (X0, A0) ∈ caltechSampleNetwork.feasiblePairs :=
    ⟨hX0, ⟨hA0_cr, hA0_cd⟩, hA0_soc⟩
  obtain ⟨p_star, hopt⟩ := caltechSampleNetwork.optimalPairs_nonempty
  rw [caltechSampleNetwork.optVal_eq_chargingObj_of_mem_optimalPairs hopt]
  have hle : chargingObj p_star.2 ≤ chargingObj A0 := hopt.2 hfeas
  have hA0_val : chargingObj A0 = -1 := by
    rw [chargingObj_apply, Fin.sum_univ_five]
    simp [A0]
  linarith

end Papers.arxiv_2205_10499
