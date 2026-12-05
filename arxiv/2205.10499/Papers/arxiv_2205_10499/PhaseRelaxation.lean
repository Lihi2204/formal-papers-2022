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

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2205_10499.ChargingNetworkModel

/-!
# PXA Phase Relaxation and Online MPC Update

Formalization of Section IV of Zixin Ye, Tongxin Li, and Steven H. Low,
*Towards Balanced Three-phase Charging: Phase Optimization in Adaptive Charging Networks*
(`arXiv:2205.10499v1`).

1. **Aggregated phase power objective and MISOCP relaxation**: `aggPhaseObj` models
   `g₁(P) = -∑ m, ∑ j, P m j` with `aggPhaseObj_mul`. `ChargingNetwork.pxaNetworkConstraint`
   bridges to `ProperCone.secondOrderCone ℂ` and is proved closed, convex, `S₃`-invariant,
   bounded by `c₁`, and compact. For arbitrary `M` and `W ≥ 0`, we establish slice compactness,
   convexity, nonemptiness, optimal existence (`ChargingNetwork.pxaOptimalPairs_nonempty`), `S₃`
   symmetry, and non-uniqueness (`ChargingNetwork.pxaOptimalPairs_nontrivial`).
2. **Two-step PXA algorithm**: `ChargingNetwork.IsPXAOutcome` couples Step 1 (MISOCP phase
   selection) and Step 2 (fixed-phase SOCP), proving existence and feasibility.
3. **Online PXA-MPC formulation and EV-profile update**:
   `ChargingNetwork.pxaFixedOldFeasiblePairs` fixes `X_old` via `Matrix.fromCols`;
   `mpcStepDemand` and `mpcEVDemandAt` model the online state update with departure invariance
   and cumulative energy conservation.

## Main declarations

- `aggPhaseObj`, `aggPhaseObj_mul`, `ChargingNetwork.pxaNetworkConstraint`,
  `ChargingNetwork.mem_pxaNetworkConstraint_iff_secondOrderCone`,
  `ChargingNetwork.le_c1_of_mem_pxaNetworkConstraint`,
  `ChargingNetwork.isCompact_pxaNetworkConstraint`, `ChargingNetwork.pxaFeasiblePairs`,
  `ChargingNetwork.pxaFeasibleSlice`, `ChargingNetwork.pxaOptVal`,
  `ChargingNetwork.pxaOptimalPairs`, `ChargingNetwork.pxaOptimalPhaseMatrices`,
  `ChargingNetwork.pxaOptimalAggMatrices`, `ChargingNetwork.pxaOptimalPairs_nonempty`,
  `ChargingNetwork.pxaOptimalPairs_nontrivial`.
- `ChargingNetwork.IsPXAOutcome`, `ChargingNetwork.IsPXAOutcome.feasible`,
  `ChargingNetwork.exists_isPXAOutcome`, `ChargingNetwork.pxaFixedOldFeasiblePairs`,
  `ChargingNetwork.pxaFixedOldOptimalPairs_nonempty`, `mpcEVDemandAt`, `mpcStepDemand`,
  `mpcDemandTrajectory`, `mpcStepDemand_departure_eq`, `mpcStepDemand_nonneg`,
  `mpc_energy_conservation`.

## Source correspondence

- `main.tex` (`arXiv:2205.10499v1`):
  - Section IV-A:
    `aggPhaseObj`, `ChargingNetwork.pxaNetworkConstraint`, `ChargingNetwork.pxaFeasiblePairs`,
    `ChargingNetwork.pxaOptVal`, `ChargingNetwork.pxaOptimalPairs`,
    `ChargingNetwork.IsPXAOutcome`, `ChargingNetwork.exists_isPXAOutcome`.
  - Section IV-B:
    `ChargingNetwork.pxaFixedOldFeasiblePairs`, `ChargingNetwork.pxaFixedOldOptimalPairs_nonempty`,
    `mpcEVDemandAt`, `mpcStepDemand`, `mpcDemandTrajectory`, `mpcStepDemand_departure_eq`,
    `mpcStepDemand_nonneg`, `mpc_energy_conservation`.

## Formalization Notes

- In Section IV-A (`main.tex`, line 606, `arXiv:2205.10499v1`), $g_{\mathbf{1}}(P) \defeq
  -\sum_{i=1}^{N} \sum_{j=1}^{T} P_{(i,j)}$ uses $N$ as a notational slip for the $3$ phase rows
  of $P \in \mathbb{R}_+^{3 \times T}$ (formalized with `Fin 3` in `aggPhaseObj`).
-/

@[expose] public section

namespace Papers.arxiv_2205_10499

open scoped BigOperators Matrix

/-! ### Aggregated phase power objective and MISOCP relaxation -/

/-- Aggregated phase power objective `g₁(P) = -∑ m, ∑ j, P m j`. -/
def aggPhaseObj {T : ℕ} (P : Matrix (Fin 3) (Fin T) ℝ) : ℝ :=
  -∑ m : Fin 3, ∑ j : Fin T, P m j

lemma aggPhaseObj_def {T : ℕ} :
    aggPhaseObj (T := T) = fun P ↦ -∑ m : Fin 3, ∑ j : Fin T, P m j := rfl

@[simp, grind =] lemma aggPhaseObj_apply {T : ℕ} (P : Matrix (Fin 3) (Fin T) ℝ) :
    aggPhaseObj P = -∑ m : Fin 3, ∑ j : Fin T, P m j := rfl

/-- Continuity of `Optimization.aggPhaseObj`. -/
@[fun_prop] theorem continuous_aggPhaseObj {T : ℕ} : Continuous (aggPhaseObj (T := T)) := by
  rw [aggPhaseObj_def]
  exact Continuous.neg (continuous_finsetSum _ fun m _ ↦
    continuous_finsetSum _ fun j _ ↦ continuous_apply_apply m j)

/-- Permuting the three phase rows leaves `Optimization.aggPhaseObj` invariant. -/
theorem aggPhaseObj_permRows {T : ℕ} (P : Matrix (Fin 3) (Fin T) ℝ) (σ : Equiv.Perm (Fin 3)) :
    aggPhaseObj (P.submatrix σ id) = aggPhaseObj P := by
  simp only [aggPhaseObj_apply, Matrix.submatrix_apply, id_eq]
  rw [Equiv.sum_comp σ (fun m ↦ ∑ j : Fin T, P m j)]

/-- For any phase selection matrix `X`, `aggPhaseObj (X * A) = chargingObj A`. -/
theorem aggPhaseObj_mul {N T : ℕ} {X : Matrix (Fin 3) (Fin N) ℝ} (hX : IsPhaseSelection X)
    (A : Matrix (Fin N) (Fin T) ℝ) : aggPhaseObj (X * A) = chargingObj A := by
  rw [aggPhaseObj_apply, chargingObj_apply]; congr 1; simp only [Matrix.mul_apply]
  calc ∑ m : Fin 3, ∑ j : Fin T, ∑ i : Fin N, X m i * A i j
      = ∑ i : Fin N, ∑ m : Fin 3, ∑ j : Fin T, X m i * A i j :=
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    _ = ∑ i : Fin N, ∑ j : Fin T, (∑ m : Fin 3, X m i) * A i j :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ i : Fin N, ∑ j : Fin T, A i j :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hX.2 i, one_mul]

private lemma phiStack_mul_map_apply_local {T : ℕ} (nRatio : ℝ) (P : Matrix (Fin 3) (Fin T) ℝ)
    (k : Fin 6) (j : Fin T) : ((phiStack nRatio) * (P.map Complex.ofReal)) k j =
      if hk : k.1 < 3 then (phi1 *ᵥ (Complex.ofReal ∘ fun m ↦ P m j)) ⟨k.1, hk⟩
      else (phi2 nRatio *ᵥ (Complex.ofReal ∘ fun m ↦ P m j)) ⟨k.1 - 3, by omega⟩ := by
  by_cases hk : k.1 < 3
  · simp only [hk, ↓reduceDIte, Matrix.mul_apply, Matrix.map_apply, Matrix.mulVec_apply_eq_sum,
      Function.comp_apply, phiStack_apply_lt hk]
  · simp only [hk, ↓reduceDIte, Matrix.mul_apply, Matrix.map_apply, Matrix.mulVec_apply_eq_sum,
      Function.comp_apply, phiStack_apply_ge hk]

namespace ChargingNetwork

variable {N T K : ℕ}

/-- Second-order cone network constraint set on aggregated phase power matrices
`P ∈ ℝ_+^{3 × T}`: nonnegativity together with `|Φ(n_r) P| ≤ C_max`. -/
def pxaNetworkConstraint (net : ChargingNetwork N T) : Set (Matrix (Fin 3) (Fin T) ℝ) :=
  {P | (∀ m j, 0 ≤ P m j) ∧ ∀ k : Fin 6, ∀ j : Fin T,
    ‖((phiStack net.nRatio) * (P.map Complex.ofReal)) k j‖ ≤ net.cMaxMatrix k j}

lemma pxaNetworkConstraint_def (net : ChargingNetwork N T) :
    net.pxaNetworkConstraint = {P | (∀ m j, 0 ≤ P m j) ∧ ∀ k : Fin 6, ∀ j : Fin T,
      ‖((phiStack net.nRatio) * (P.map Complex.ofReal)) k j‖ ≤ net.cMaxMatrix k j} := rfl

@[simp, grind =] lemma mem_pxaNetworkConstraint_iff (net : ChargingNetwork N T)
    (P : Matrix (Fin 3) (Fin T) ℝ) : P ∈ net.pxaNetworkConstraint ↔ (∀ m j, 0 ≤ P m j) ∧
      ∀ k : Fin 6, ∀ j : Fin T,
        ‖((phiStack net.nRatio) * (P.map Complex.ofReal)) k j‖ ≤ net.cMaxMatrix k j := .rfl

/-- Reformulation of `ChargingNetwork.pxaNetworkConstraint` via `ProperCone.secondOrderCone ℂ`. -/
theorem mem_pxaNetworkConstraint_iff_secondOrderCone (net : ChargingNetwork N T)
    (P : Matrix (Fin 3) (Fin T) ℝ) :
    P ∈ net.pxaNetworkConstraint ↔ (∀ m j, 0 ≤ P m j) ∧ ∀ k : Fin 6, ∀ j : Fin T,
      WithLp.toLp 2 (net.cMaxMatrix k j,
        ((phiStack net.nRatio) * (P.map Complex.ofReal)) k j) ∈
        ProperCone.secondOrderCone ℂ := by
  simp only [mem_pxaNetworkConstraint_iff, ProperCone.mem_secondOrderCone_iff, WithLp.toLp_snd,
    WithLp.toLp_fst]

/-- If `(X, A)` satisfies `networkConstraint`, then `X * A` satisfies `pxaNetworkConstraint`. -/
theorem mul_mem_pxaNetworkConstraint_of_mem_networkConstraint (net : ChargingNetwork N T)
    {X : Matrix (Fin 3) (Fin N) ℝ} {A : Matrix (Fin N) (Fin T) ℝ}
    (hp : (X, A) ∈ net.networkConstraint) : X * A ∈ net.pxaNetworkConstraint := by
  rw [mem_networkConstraint_iff] at hp
  refine ⟨fun m j ↦ ?_, hp.2⟩
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg ((mem_phaseSelectionSet_iff X).mp hp.1.1 |>.nonneg m i) (hp.1.2 i j)

/-- The zero matrix belongs to `ChargingNetwork.pxaNetworkConstraint`. -/
theorem zero_mem_pxaNetworkConstraint (net : ChargingNetwork N T) :
    (0 : Matrix (Fin 3) (Fin T) ℝ) ∈ net.pxaNetworkConstraint := by
  refine ⟨fun m j ↦ by simp, fun k j ↦ ?_⟩
  have hzero :
      ((phiStack net.nRatio) * ((0 : Matrix (Fin 3) (Fin T) ℝ).map Complex.ofReal)) k j = 0 := by
    simp [Matrix.mul_apply]
  rw [hzero, norm_zero, cMaxMatrix_apply]
  split_ifs; exacts [net.c1_nonneg, net.c2_nonneg]

private lemma norm_phi_perm_eq (net : ChargingNetwork N T) (P : Matrix (Fin 3) (Fin T) ℝ)
    (σ : Equiv.Perm (Fin 3)) (k : Fin 6) (j : Fin T) :
    ∃ k' : Fin 6, (k.1 < 3 ↔ k'.1 < 3) ∧
      ‖((phiStack net.nRatio) * ((P.submatrix σ id).map Complex.ofReal)) k j‖ =
        ‖((phiStack net.nRatio) * (P.map Complex.ofReal)) k' j‖ := by
  let v : Fin 3 → ℝ := fun m ↦ P m j
  rw [phiStack_mul_map_apply_local]
  change ∃ k' : Fin 6, (k.1 < 3 ↔ k'.1 < 3) ∧
    ‖if hk : k.1 < 3 then (phi1 *ᵥ (Complex.ofReal ∘ (v ∘ σ))) ⟨k.1, hk⟩
     else (phi2 net.nRatio *ᵥ (Complex.ofReal ∘ (v ∘ σ))) ⟨k.1 - 3, by omega⟩‖ = _
  split_ifs with hk
  · obtain ⟨k', hk'⟩ := exists_norm_phi1_mulVec_comp_eq v σ ⟨k.1, hk⟩
    refine ⟨⟨k'.1, by omega⟩, by simp [hk, k'.2], ?_⟩
    rw [phiStack_mul_map_apply_local]; simp [k'.2, hk', v]
  · obtain ⟨k', hk'⟩ := exists_norm_phi2_mulVec_comp_eq net.nRatio v σ ⟨k.1 - 3, by omega⟩
    refine ⟨⟨k'.1 + 3, by omega⟩, by simp only [hk, false_iff, not_lt]; omega, ?_⟩
    rw [phiStack_mul_map_apply_local]
    have hk'3 : ¬ (⟨k'.1 + 3, by omega⟩ : Fin 6).1 < 3 := by dsimp; omega
    have hsub : (⟨(k'.1 + 3) - 3, by omega⟩ : Fin 3) = k' := by ext; simp
    simpa [hk'3, hsub, v] using hk'

/-- Row permutations preserve membership in `ChargingNetwork.pxaNetworkConstraint`. -/
theorem pxaNetworkConstraint_permRows (net : ChargingNetwork N T)
    {P : Matrix (Fin 3) (Fin T) ℝ} (hP : P ∈ net.pxaNetworkConstraint)
    (σ : Equiv.Perm (Fin 3)) : P.submatrix σ id ∈ net.pxaNetworkConstraint := by
  refine ⟨fun m j ↦ hP.1 (σ m) j, fun k j ↦ ?_⟩
  obtain ⟨k', hiff, hnorm⟩ := net.norm_phi_perm_eq P σ k j
  rw [hnorm]; refine (hP.2 k' j).trans_eq ?_
  simp [cMaxMatrix_apply, hiff]

/-- `ChargingNetwork.pxaNetworkConstraint` is closed. -/
theorem isClosed_pxaNetworkConstraint (net : ChargingNetwork N T) :
    IsClosed net.pxaNetworkConstraint := by
  have heq : net.pxaNetworkConstraint =
      (⋂ (m : Fin 3) (j : Fin T), {P : Matrix (Fin 3) (Fin T) ℝ | 0 ≤ P m j}) ∩
      (⋂ (k : Fin 6) (j : Fin T), {P : Matrix (Fin 3) (Fin T) ℝ |
        ‖((phiStack net.nRatio) * (P.map Complex.ofReal)) k j‖ ≤ net.cMaxMatrix k j}) := by
    ext P; simp only [mem_pxaNetworkConstraint_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun m ↦ isClosed_iInter fun j ↦
    isClosed_le continuous_const (continuous_apply_apply m j))
    (isClosed_iInter fun k ↦ isClosed_iInter fun j ↦ isClosed_le (Continuous.norm ?_)
      continuous_const)
  simp only [Matrix.mul_apply, Matrix.map_apply]
  exact continuous_finsetSum _ fun m _ ↦
    continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply_apply m j))

/-- `ChargingNetwork.pxaNetworkConstraint` is convex. -/
theorem convex_pxaNetworkConstraint (net : ChargingNetwork N T) :
    Convex ℝ net.pxaNetworkConstraint := by
  intro P hP Q hQ a b ha hb hab
  refine ⟨fun m j ↦ add_nonneg (mul_nonneg ha (hP.1 m j)) (mul_nonneg hb (hQ.1 m j)), fun k j ↦ ?_⟩
  have hlin : ((phiStack net.nRatio) * ((a • P + b • Q).map Complex.ofReal)) k j =
      (a : ℂ) * ((phiStack net.nRatio) * (P.map Complex.ofReal)) k j +
        (b : ℂ) * ((phiStack net.nRatio) * (Q.map Complex.ofReal)) k j := by
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul, mul_add, Finset.sum_add_distrib]
    congr 1 <;> rw [Finset.mul_sum] <;> refine Finset.sum_congr rfl fun m _ ↦ ?_ <;> ring
  rw [hlin]
  calc ‖(a : ℂ) * _ + (b : ℂ) * _‖ ≤ ‖(a : ℂ) * _‖ + ‖(b : ℂ) * _‖ := norm_add_le _ _
    _ = a * ‖((phiStack net.nRatio) * (P.map Complex.ofReal)) k j‖ +
        b * ‖((phiStack net.nRatio) * (Q.map Complex.ofReal)) k j‖ := by
      simp [Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * net.cMaxMatrix k j + b * net.cMaxMatrix k j :=
      add_le_add (mul_le_mul_of_nonneg_left (hP.2 k j) ha)
        (mul_le_mul_of_nonneg_left (hQ.2 k j) hb)
    _ = net.cMaxMatrix k j := by rw [← add_mul, hab, one_mul]

private lemma phi1_row_norm_sq_le (net : ChargingNetwork N T) {P : Matrix (Fin 3) (Fin T) ℝ}
    (hP : P ∈ net.pxaNetworkConstraint) (k : Fin 3) (j : Fin T) :
    ‖(phi1 *ᵥ (Complex.ofReal ∘ fun r ↦ P r j)) k‖ ^ 2 ≤ net.c1 ^ 2 := by
  have hle := hP.2 ⟨k.1, by omega⟩ j
  rw [phiStack_mul_map_apply_local] at hle
  have hk : (⟨k.1, by omega⟩ : Fin 6).1 < 3 := k.2
  simp only [hk, ↓reduceDIte, cMaxMatrix_apply, ↓reduceIte] at hle
  exact (sq_le_sq₀ (norm_nonneg _) net.c1_nonneg).mpr hle

/-- Every entry of `P ∈ net.pxaNetworkConstraint` is bounded above by the secondary limit `c₁`. -/
theorem le_c1_of_mem_pxaNetworkConstraint (net : ChargingNetwork N T)
    {P : Matrix (Fin 3) (Fin T) ℝ} (hP : P ∈ net.pxaNetworkConstraint)
    (m : Fin 3) (j : Fin T) : P m j ≤ net.c1 := by
  have h0 := hP.1 0 j; have h1 := hP.1 1 j; have h2 := hP.1 2 j
  rw [← sq_le_sq₀ (hP.1 m j) net.c1_nonneg]
  fin_cases m <;> dsimp
  · have hsq := net.phi1_row_norm_sq_le hP 0 j
    rw [norm_sq_phi1_mulVec_zero] at hsq; nlinarith [sq_nonneg (P 2 j), mul_nonneg h0 h2]
  · have hsq := net.phi1_row_norm_sq_le hP 1 j
    rw [norm_sq_phi1_mulVec_one] at hsq; nlinarith [sq_nonneg (P 0 j), mul_nonneg h1 h0]
  · have hsq := net.phi1_row_norm_sq_le hP 2 j
    rw [norm_sq_phi1_mulVec_two] at hsq; nlinarith [sq_nonneg (P 1 j), mul_nonneg h2 h1]

/-- `ChargingNetwork.pxaNetworkConstraint` is compact. -/
theorem isCompact_pxaNetworkConstraint (net : ChargingNetwork N T) :
    IsCompact net.pxaNetworkConstraint := by
  let box : Set (Matrix (Fin 3) (Fin T) ℝ) :=
    (Matrix.of (α := ℝ) (m := Fin 3) (n := Fin T)) ''
      Set.univ.pi fun (_ : Fin 3) ↦ Set.univ.pi fun (_ : Fin T) ↦ Set.Icc (0 : ℝ) net.c1
  have hcont : Continuous (Matrix.of (α := ℝ) (m := Fin 3) (n := Fin T)) :=
    continuous_iff_continuousAt.mpr fun _ ↦ Continuous.continuousAt continuous_id
  have hbox_compact : IsCompact box :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).image hcont
  refine hbox_compact.of_isClosed_subset net.isClosed_pxaNetworkConstraint fun P hP ↦
    ⟨fun m j ↦ P m j, fun m _ j _ ↦ ⟨hP.1 m j, net.le_c1_of_mem_pxaNetworkConstraint hP m j⟩, rfl⟩

/-- Feasible set of pairs `(X, P) ∈ 𝒳 × ℝ_+^{3 × T}` for the MISOCP phase relaxation with
constraint matrices `M` and `W`. -/
def pxaFeasiblePairs (net : ChargingNetwork N T) (M : Matrix (Fin T) (Fin K) ℝ)
    (W : Matrix (Fin N) (Fin K) ℝ) :
    Set (Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin T) ℝ) :=
  {p | p.1 ∈ phaseSelectionSet N ∧ p.2 ∈ net.pxaNetworkConstraint ∧
    ∀ m k, (p.2 * M) m k ≤ (p.1 * W) m k}

lemma pxaFeasiblePairs_def (net : ChargingNetwork N T) (M : Matrix (Fin T) (Fin K) ℝ)
    (W : Matrix (Fin N) (Fin K) ℝ) : net.pxaFeasiblePairs M W =
      {p | p.1 ∈ phaseSelectionSet N ∧ p.2 ∈ net.pxaNetworkConstraint ∧
        ∀ m k, (p.2 * M) m k ≤ (p.1 * W) m k} := rfl

@[simp, grind =] lemma mem_pxaFeasiblePairs_iff (net : ChargingNetwork N T)
    (M : Matrix (Fin T) (Fin K) ℝ) (W : Matrix (Fin N) (Fin K) ℝ)
    (p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin T) ℝ) :
    p ∈ net.pxaFeasiblePairs M W ↔ p.1 ∈ phaseSelectionSet N ∧
      p.2 ∈ net.pxaNetworkConstraint ∧ ∀ m k, (p.2 * M) m k ≤ (p.1 * W) m k := .rfl

/-- Simultaneous row permutations of `X` and `P` preserve `ChargingNetwork.pxaFeasiblePairs`. -/
theorem pxaFeasiblePairs_permRows (net : ChargingNetwork N T)
    {M : Matrix (Fin T) (Fin K) ℝ} {W : Matrix (Fin N) (Fin K) ℝ}
    {X : Matrix (Fin 3) (Fin N) ℝ} {P : Matrix (Fin 3) (Fin T) ℝ}
    (hp : (X, P) ∈ net.pxaFeasiblePairs M W) (σ : Equiv.Perm (Fin 3)) :
    (X.submatrix σ id, P.submatrix σ id) ∈ net.pxaFeasiblePairs M W := by
  rcases hp with ⟨hX, hP, hPM⟩
  refine ⟨permRows_mem_phaseSelectionSet hX σ, net.pxaNetworkConstraint_permRows hP σ, fun m k ↦ ?_⟩
  simpa only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq] using hPM (σ m) k

/-- Fixed-phase feasible `P`-slice of `ChargingNetwork.pxaFeasiblePairs`. -/
def pxaFeasibleSlice (net : ChargingNetwork N T) (M : Matrix (Fin T) (Fin K) ℝ)
    (W : Matrix (Fin N) (Fin K) ℝ) (X : Matrix (Fin 3) (Fin N) ℝ) :
    Set (Matrix (Fin 3) (Fin T) ℝ) := {P | (X, P) ∈ net.pxaFeasiblePairs M W}

lemma pxaFeasibleSlice_def (net : ChargingNetwork N T) (M : Matrix (Fin T) (Fin K) ℝ)
    (W : Matrix (Fin N) (Fin K) ℝ) (X : Matrix (Fin 3) (Fin N) ℝ) :
    net.pxaFeasibleSlice M W X = {P | (X, P) ∈ net.pxaFeasiblePairs M W} := rfl

@[simp, grind =] lemma mem_pxaFeasibleSlice_iff (net : ChargingNetwork N T)
    (M : Matrix (Fin T) (Fin K) ℝ) (W : Matrix (Fin N) (Fin K) ℝ)
    (X : Matrix (Fin 3) (Fin N) ℝ) (P : Matrix (Fin 3) (Fin T) ℝ) :
    P ∈ net.pxaFeasibleSlice M W X ↔ (X, P) ∈ net.pxaFeasiblePairs M W := .rfl

private lemma pxaFeasibleSlice_eq_inter (net : ChargingNetwork N T) (M : Matrix (Fin T) (Fin K) ℝ)
    (W : Matrix (Fin N) (Fin K) ℝ) {X : Matrix (Fin 3) (Fin N) ℝ} (hX : X ∈ phaseSelectionSet N) :
    net.pxaFeasibleSlice M W X = net.pxaNetworkConstraint ∩ ⋂ (m : Fin 3) (k : Fin K),
      {P : Matrix (Fin 3) (Fin T) ℝ | (P * M) m k ≤ (X * W) m k} := by
  ext P; simp only [mem_pxaFeasibleSlice_iff, mem_pxaFeasiblePairs_iff, Set.mem_inter_iff,
    Set.mem_iInter, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun h ↦ ⟨hX, h.1, h.2⟩⟩

private lemma pxaFeasibleSlice_eq_empty (net : ChargingNetwork N T) (M : Matrix (Fin T) (Fin K) ℝ)
    (W : Matrix (Fin N) (Fin K) ℝ) {X : Matrix (Fin 3) (Fin N) ℝ} (hX : X ∉ phaseSelectionSet N) :
    net.pxaFeasibleSlice M W X = ∅ := by
  ext P; simp only [mem_pxaFeasibleSlice_iff, mem_pxaFeasiblePairs_iff, Set.mem_empty_iff_false,
    iff_false, not_and]; exact fun hX' ↦ False.elim (hX hX')

/-- Every fixed-phase `P`-slice of the MISOCP phase relaxation is compact. -/
theorem isCompact_pxaFeasibleSlice (net : ChargingNetwork N T) (M : Matrix (Fin T) (Fin K) ℝ)
    (W : Matrix (Fin N) (Fin K) ℝ) (X : Matrix (Fin 3) (Fin N) ℝ) :
    IsCompact (net.pxaFeasibleSlice M W X) := by
  by_cases hX : X ∈ phaseSelectionSet N
  · rw [net.pxaFeasibleSlice_eq_inter M W hX]
    refine net.isCompact_pxaNetworkConstraint.inter_right
      (isClosed_iInter fun m ↦ isClosed_iInter fun k ↦ isClosed_le ?_ continuous_const)
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun j _ ↦ (continuous_apply_apply m j).mul continuous_const
  · rw [net.pxaFeasibleSlice_eq_empty M W hX]; exact isCompact_empty

/-- Every fixed-phase `P`-slice of the MISOCP phase relaxation is convex. -/
theorem convex_pxaFeasibleSlice (net : ChargingNetwork N T) (M : Matrix (Fin T) (Fin K) ℝ)
    (W : Matrix (Fin N) (Fin K) ℝ) (X : Matrix (Fin 3) (Fin N) ℝ) :
    Convex ℝ (net.pxaFeasibleSlice M W X) := by
  by_cases hX : X ∈ phaseSelectionSet N
  · rw [net.pxaFeasibleSlice_eq_inter M W hX]
    refine net.convex_pxaNetworkConstraint.inter (convex_iInter fun m ↦ convex_iInter fun k ↦ ?_)
    intro P hP Q hQ a b ha hb hab
    have hlin : ((a • P + b • Q) * M) m k = a * (P * M) m k + b * (Q * M) m k := by
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib]
      congr 1 <;> rw [Finset.mul_sum] <;> refine Finset.sum_congr rfl fun j _ ↦ ?_ <;> ring
    change ((a • P + b • Q) * M) m k ≤ (X * W) m k; rw [hlin]
    calc a * (P * M) m k + b * (Q * M) m k ≤ a * (X * W) m k + b * (X * W) m k :=
          add_le_add (mul_le_mul_of_nonneg_left hP ha) (mul_le_mul_of_nonneg_left hQ hb)
      _ = (X * W) m k := by rw [← add_mul, hab, one_mul]
  · rw [net.pxaFeasibleSlice_eq_empty M W hX]; exact convex_empty

/-- For `0 ≤ W` and any valid phase selection matrix `X ∈ 𝒳`, the slice `pxaFeasibleSlice M W X`
is nonempty (containing `0`). -/
theorem pxaFeasibleSlice_nonempty (net : ChargingNetwork N T) (M : Matrix (Fin T) (Fin K) ℝ)
    {W : Matrix (Fin N) (Fin K) ℝ} (hW : ∀ i k, 0 ≤ W i k)
    {X : Matrix (Fin 3) (Fin N) ℝ} (hX : X ∈ phaseSelectionSet N) :
    (net.pxaFeasibleSlice M W X).Nonempty := by
  refine ⟨0, hX, net.zero_mem_pxaNetworkConstraint, fun m k ↦ ?_⟩
  rw [Matrix.zero_mul, Matrix.zero_apply, Matrix.mul_apply]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg ((mem_phaseSelectionSet_iff X).mp hX |>.nonneg m i) (hW i k)

/-- For `0 ≤ W` and `X ∈ 𝒳`, the fixed-phase MISOCP slice attains its minimum of `aggPhaseObj`. -/
theorem exists_isMinOn_pxaFeasibleSlice (net : ChargingNetwork N T) (M : Matrix (Fin T) (Fin K) ℝ)
    {W : Matrix (Fin N) (Fin K) ℝ} (hW : ∀ i k, 0 ≤ W i k)
    {X : Matrix (Fin 3) (Fin N) ℝ} (hX : X ∈ phaseSelectionSet N) :
    ∃ P ∈ net.pxaFeasibleSlice M W X, IsMinOn aggPhaseObj (net.pxaFeasibleSlice M W X) P :=
  (net.isCompact_pxaFeasibleSlice M W X).exists_isMinOn
    (net.pxaFeasibleSlice_nonempty M hW hX) continuous_aggPhaseObj.continuousOn

/-- Optimal value `p₂*` of the MISOCP phase-relaxation problem. -/
noncomputable def pxaOptVal (net : ChargingNetwork N T) (M : Matrix (Fin T) (Fin K) ℝ)
    (W : Matrix (Fin N) (Fin K) ℝ) : ℝ :=
  sInf (aggPhaseObj '' (Prod.snd '' net.pxaFeasiblePairs M W))

lemma pxaOptVal_def (net : ChargingNetwork N T) (M : Matrix (Fin T) (Fin K) ℝ)
    (W : Matrix (Fin N) (Fin K) ℝ) :
    net.pxaOptVal M W = sInf (aggPhaseObj '' (Prod.snd '' net.pxaFeasiblePairs M W)) := rfl

/-- Set of optimal pairs `(X*, P*)` for the MISOCP phase relaxation. -/
def pxaOptimalPairs (net : ChargingNetwork N T) (M : Matrix (Fin T) (Fin K) ℝ)
    (W : Matrix (Fin N) (Fin K) ℝ) :
    Set (Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin T) ℝ) :=
  {p ∈ net.pxaFeasiblePairs M W | IsMinOn (fun q ↦ aggPhaseObj q.2) (net.pxaFeasiblePairs M W) p}

lemma pxaOptimalPairs_def (net : ChargingNetwork N T) (M : Matrix (Fin T) (Fin K) ℝ)
    (W : Matrix (Fin N) (Fin K) ℝ) : net.pxaOptimalPairs M W =
      {p ∈ net.pxaFeasiblePairs M W |
        IsMinOn (fun q ↦ aggPhaseObj q.2) (net.pxaFeasiblePairs M W) p} := rfl

@[simp, grind =] lemma mem_pxaOptimalPairs_iff (net : ChargingNetwork N T)
    (M : Matrix (Fin T) (Fin K) ℝ) (W : Matrix (Fin N) (Fin K) ℝ)
    (p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin T) ℝ) :
    p ∈ net.pxaOptimalPairs M W ↔ p ∈ net.pxaFeasiblePairs M W ∧
      IsMinOn (fun q ↦ aggPhaseObj q.2) (net.pxaFeasiblePairs M W) p := .rfl

/-- Set of optimal phase selection matrices produced by the MISOCP phase relaxation. -/
def pxaOptimalPhaseMatrices (net : ChargingNetwork N T) (M : Matrix (Fin T) (Fin K) ℝ)
    (W : Matrix (Fin N) (Fin K) ℝ) : Set (Matrix (Fin 3) (Fin N) ℝ) :=
  Prod.fst '' net.pxaOptimalPairs M W

lemma pxaOptimalPhaseMatrices_def (net : ChargingNetwork N T) (M : Matrix (Fin T) (Fin K) ℝ)
    (W : Matrix (Fin N) (Fin K) ℝ) :
    net.pxaOptimalPhaseMatrices M W = Prod.fst '' net.pxaOptimalPairs M W := rfl

@[simp, grind =] lemma mem_pxaOptimalPhaseMatrices_iff (net : ChargingNetwork N T)
    (M : Matrix (Fin T) (Fin K) ℝ) (W : Matrix (Fin N) (Fin K) ℝ)
    (X : Matrix (Fin 3) (Fin N) ℝ) : X ∈ net.pxaOptimalPhaseMatrices M W ↔
      ∃ P : Matrix (Fin 3) (Fin T) ℝ, (X, P) ∈ net.pxaOptimalPairs M W := by
  simp only [pxaOptimalPhaseMatrices_def, Set.mem_image, Prod.exists, exists_and_right,
    exists_eq_right]

/-- Set `𝒫*` of optimal aggregated phase power matrices for the MISOCP phase relaxation. -/
def pxaOptimalAggMatrices (net : ChargingNetwork N T) (M : Matrix (Fin T) (Fin K) ℝ)
    (W : Matrix (Fin N) (Fin K) ℝ) : Set (Matrix (Fin 3) (Fin T) ℝ) :=
  Prod.snd '' net.pxaOptimalPairs M W

lemma pxaOptimalAggMatrices_def (net : ChargingNetwork N T) (M : Matrix (Fin T) (Fin K) ℝ)
    (W : Matrix (Fin N) (Fin K) ℝ) :
    net.pxaOptimalAggMatrices M W = Prod.snd '' net.pxaOptimalPairs M W := rfl

@[simp, grind =] lemma mem_pxaOptimalAggMatrices_iff (net : ChargingNetwork N T)
    (M : Matrix (Fin T) (Fin K) ℝ) (W : Matrix (Fin N) (Fin K) ℝ)
    (P : Matrix (Fin 3) (Fin T) ℝ) : P ∈ net.pxaOptimalAggMatrices M W ↔
      ∃ X : Matrix (Fin 3) (Fin N) ℝ, (X, P) ∈ net.pxaOptimalPairs M W := by
  simp only [pxaOptimalAggMatrices_def, Set.mem_image, Prod.exists, exists_eq_right]

/-- The image of feasible aggregated phase power matrices under `aggPhaseObj` is bounded below. -/
theorem bddBelow_pxaFeasibleObj (net : ChargingNetwork N T) (M : Matrix (Fin T) (Fin K) ℝ)
    (W : Matrix (Fin N) (Fin K) ℝ) :
    BddBelow (aggPhaseObj '' (Prod.snd '' net.pxaFeasiblePairs M W)) := by
  refine ⟨-(3 * (T : ℝ) * net.c1), ?_⟩
  rintro y ⟨P, ⟨p, hp, rfl⟩, rfl⟩; rw [aggPhaseObj_apply]
  have hbound : ∑ m : Fin 3, ∑ j : Fin T, p.2 m j ≤ 3 * (T : ℝ) * net.c1 := by
    calc ∑ m : Fin 3, ∑ j : Fin T, p.2 m j ≤ ∑ _m : Fin 3, ∑ _j : Fin T, net.c1 :=
          Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun j _ ↦
            net.le_c1_of_mem_pxaNetworkConstraint hp.2.1 m j
      _ = 3 * (T : ℝ) * net.c1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]; ring
  linarith

/-- Any feasible pair `(X, P)` gives an upper bound `net.pxaOptVal M W ≤ aggPhaseObj P`. -/
theorem pxaOptVal_le_aggPhaseObj_of_mem (net : ChargingNetwork N T)
    {M : Matrix (Fin T) (Fin K) ℝ} {W : Matrix (Fin N) (Fin K) ℝ}
    {p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin T) ℝ}
    (hp : p ∈ net.pxaFeasiblePairs M W) : net.pxaOptVal M W ≤ aggPhaseObj p.2 := by
  rw [pxaOptVal_def]; exact csInf_le (net.bddBelow_pxaFeasibleObj M W) ⟨p.2, ⟨p, hp, rfl⟩, rfl⟩

/-- Any optimal pair `(X*, P*) ∈ net.pxaOptimalPairs M W` attains `net.pxaOptVal M W`. -/
theorem pxaOptVal_eq_aggPhaseObj_of_mem_pxaOptimalPairs (net : ChargingNetwork N T)
    {M : Matrix (Fin T) (Fin K) ℝ} {W : Matrix (Fin N) (Fin K) ℝ}
    {p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin T) ℝ}
    (hp : p ∈ net.pxaOptimalPairs M W) : net.pxaOptVal M W = aggPhaseObj p.2 := by
  apply le_antisymm (net.pxaOptVal_le_aggPhaseObj_of_mem hp.1)
  rw [pxaOptVal_def]
  exact le_csInf ⟨aggPhaseObj p.2, p.2, ⟨p, hp.1, rfl⟩, rfl⟩
    (by rintro y ⟨P, ⟨q, hq, rfl⟩, rfl⟩; exact hp.2 hq)

private lemma exists_min_on_finite_phase_slices {N : ℕ} {α : Type*}
    (P : Matrix (Fin 3) (Fin N) ℝ → α → Prop) (obj : α → ℝ)
    (hslice : ∀ X ∈ phaseSelectionSet N, ∃ a : α, P X a ∧ ∀ b, P X b → obj a ≤ obj b) :
    ∃ X_star ∈ phaseSelectionSet N, ∃ a_star : α,
      P X_star a_star ∧ ∀ X ∈ phaseSelectionSet N, ∀ b, P X b → obj a_star ≤ obj b := by
  classical
  have hfin := finite_phaseSelectionSet N
  have hne_X : hfin.toFinset.Nonempty :=
    ⟨((phaseSelectionEquiv N).symm (fun _ ↦ 0)).1,
      hfin.mem_toFinset.mpr ((phaseSelectionEquiv N).symm (fun _ ↦ 0)).2⟩
  choose a_opt ha_mem ha_min using fun X : {X // X ∈ phaseSelectionSet N} ↦ hslice X.1 X.2
  let g : Matrix (Fin 3) (Fin N) ℝ → ℝ := fun X ↦
    if hX : X ∈ phaseSelectionSet N then obj (a_opt ⟨X, hX⟩) else 0
  obtain ⟨X_star, hX_star_mem, hX_star_min⟩ := hfin.toFinset.exists_min_image g hne_X
  have hX_star : X_star ∈ phaseSelectionSet N := hfin.mem_toFinset.mp hX_star_mem
  refine ⟨X_star, hX_star, a_opt ⟨X_star, hX_star⟩, ha_mem ⟨X_star, hX_star⟩,
    fun X hX b hb ↦ ?_⟩
  have hmin1 : obj (a_opt ⟨X, hX⟩) ≤ obj b := ha_min ⟨X, hX⟩ b hb
  have hmin2 := hX_star_min X (hfin.mem_toFinset.mpr hX)
  dsimp [g] at hmin2; simp only [hX_star, hX, ↓reduceDIte] at hmin2; exact hmin2.trans hmin1

/-- When `0 ≤ W`, the optimal solution set `ChargingNetwork.pxaOptimalPairs` is nonempty. -/
theorem pxaOptimalPairs_nonempty (net : ChargingNetwork N T) (M : Matrix (Fin T) (Fin K) ℝ)
    {W : Matrix (Fin N) (Fin K) ℝ} (hW : ∀ i k, 0 ≤ W i k) :
    (net.pxaOptimalPairs M W).Nonempty := by
  obtain ⟨X_star, _, P_star, hP_mem, hP_min⟩ := exists_min_on_finite_phase_slices (N := N)
    (fun X P ↦ (X, P) ∈ net.pxaFeasiblePairs M W) aggPhaseObj fun X hX ↦ by
      obtain ⟨P, hP, hmin⟩ := net.exists_isMinOn_pxaFeasibleSlice M hW hX
      exact ⟨P, hP, fun Q hQ ↦ hmin hQ⟩
  exact ⟨(X_star, P_star), hP_mem, fun q hq ↦ hP_min q.1 hq.1 q.2 hq⟩

/-- Simultaneous row permutations preserve membership in `ChargingNetwork.pxaOptimalPairs`. -/
theorem pxaOptimalPairs_permRows (net : ChargingNetwork N T)
    {M : Matrix (Fin T) (Fin K) ℝ} {W : Matrix (Fin N) (Fin K) ℝ}
    {X : Matrix (Fin 3) (Fin N) ℝ} {P : Matrix (Fin 3) (Fin T) ℝ}
    (hp : (X, P) ∈ net.pxaOptimalPairs M W) (σ : Equiv.Perm (Fin 3)) :
    (X.submatrix σ id, P.submatrix σ id) ∈ net.pxaOptimalPairs M W := by
  refine ⟨net.pxaFeasiblePairs_permRows hp.1 σ, fun q hq ↦ ?_⟩
  change aggPhaseObj (P.submatrix σ id) ≤ aggPhaseObj q.2
  rw [aggPhaseObj_permRows]; exact hp.2 hq

/-- For `N ≥ 1` and `0 ≤ W`, `ChargingNetwork.pxaOptimalPairs` is nontrivial (non-singleton). -/
theorem pxaOptimalPairs_nontrivial [NeZero N] (net : ChargingNetwork N T)
    (M : Matrix (Fin T) (Fin K) ℝ) {W : Matrix (Fin N) (Fin K) ℝ} (hW : ∀ i k, 0 ≤ W i k) :
    (net.pxaOptimalPairs M W).Nontrivial := by
  obtain ⟨⟨X, P⟩, hp⟩ := net.pxaOptimalPairs_nonempty M hW
  obtain ⟨σ, hσ⟩ := exists_permRows_ne hp.1.1
  refine ⟨(X, P), hp, (X.submatrix σ id, P.submatrix σ id), net.pxaOptimalPairs_permRows hp σ, ?_⟩
  intro heq; exact hσ (congrArg Prod.fst heq).symm

/-! ### Two-step PXA algorithm -/

/-- Outcome predicate for the two-step PXA algorithm: `X` solves the MISOCP phase relaxation
and `A` solves the fixed-phase SOCP subproblem on `net.feasibleSlice X`. -/
def IsPXAOutcome (net : ChargingNetwork N T) (M : Matrix (Fin T) (Fin K) ℝ)
    (W : Matrix (Fin N) (Fin K) ℝ) (X : Matrix (Fin 3) (Fin N) ℝ)
    (A : Matrix (Fin N) (Fin T) ℝ) : Prop :=
  X ∈ net.pxaOptimalPhaseMatrices M W ∧
    A ∈ net.feasibleSlice X ∧ IsMinOn chargingObj (net.feasibleSlice X) A

lemma isPXAOutcome_def (net : ChargingNetwork N T) (M : Matrix (Fin T) (Fin K) ℝ)
    (W : Matrix (Fin N) (Fin K) ℝ) (X : Matrix (Fin 3) (Fin N) ℝ)
    (A : Matrix (Fin N) (Fin T) ℝ) : net.IsPXAOutcome M W X A =
      (X ∈ net.pxaOptimalPhaseMatrices M W ∧
        A ∈ net.feasibleSlice X ∧ IsMinOn chargingObj (net.feasibleSlice X) A) := rfl

@[simp, grind =] lemma isPXAOutcome_iff (net : ChargingNetwork N T)
    (M : Matrix (Fin T) (Fin K) ℝ) (W : Matrix (Fin N) (Fin K) ℝ)
    (X : Matrix (Fin 3) (Fin N) ℝ) (A : Matrix (Fin N) (Fin T) ℝ) :
    net.IsPXAOutcome M W X A ↔ X ∈ net.pxaOptimalPhaseMatrices M W ∧
      A ∈ net.feasibleSlice X ∧ IsMinOn chargingObj (net.feasibleSlice X) A := .rfl

/-- Every outcome `(X, A)` of the PXA algorithm is primal feasible for the phase optimization
problem. -/
theorem IsPXAOutcome.feasible {net : ChargingNetwork N T}
    {M : Matrix (Fin T) (Fin K) ℝ} {W : Matrix (Fin N) (Fin K) ℝ}
    {X : Matrix (Fin 3) (Fin N) ℝ} {A : Matrix (Fin N) (Fin T) ℝ}
    (h : net.IsPXAOutcome M W X A) : (X, A) ∈ net.feasiblePairs :=
  (mem_feasibleSlice_iff net X A).mp h.2.1

/-- When `0 ≤ W`, the two-step PXA algorithm admits at least one outcome `(X, A)`. -/
theorem exists_isPXAOutcome (net : ChargingNetwork N T) (M : Matrix (Fin T) (Fin K) ℝ)
    {W : Matrix (Fin N) (Fin K) ℝ} (hW : ∀ i k, 0 ≤ W i k) :
    ∃ X A, net.IsPXAOutcome M W X A := by
  obtain ⟨⟨X, P⟩, hXP⟩ := net.pxaOptimalPairs_nonempty M hW
  obtain ⟨A, hA_mem, hA_min⟩ := net.exists_isMinOn_feasibleSlice hXP.1.1
  exact ⟨X, A, (net.mem_pxaOptimalPhaseMatrices_iff M W X).mpr ⟨P, hXP⟩, hA_mem, hA_min⟩

/-- Row permutations of `X` preserve fixed-phase feasible slices `net.feasibleSlice X`. -/
theorem feasibleSlice_permRows (net : ChargingNetwork N T) (X : Matrix (Fin 3) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin 3)) :
    net.feasibleSlice (X.submatrix σ id) = net.feasibleSlice X := by
  ext A; simp only [mem_feasibleSlice_iff, mem_feasiblePairs_iff]
  constructor
  · intro ⟨hX, hA, hsoc⟩
    have hσ : (X.submatrix σ id).submatrix σ.symm id = X := by ext m i; simp
    refine ⟨?_, hA, ?_⟩
    · rw [← hσ]; exact permRows_mem_phaseSelectionSet hX σ.symm
    · have hsoc' := net.networkConstraint_permRows hsoc σ.symm; rwa [hσ] at hsoc'
  · intro ⟨hX, hA, hsoc⟩
    exact ⟨permRows_mem_phaseSelectionSet hX σ, hA, net.networkConstraint_permRows hsoc σ⟩

/-- Row permutations preserve `ChargingNetwork.IsPXAOutcome`. -/
theorem IsPXAOutcome.permRows {net : ChargingNetwork N T}
    {M : Matrix (Fin T) (Fin K) ℝ} {W : Matrix (Fin N) (Fin K) ℝ}
    {X : Matrix (Fin 3) (Fin N) ℝ} {A : Matrix (Fin N) (Fin T) ℝ}
    (h : net.IsPXAOutcome M W X A) (σ : Equiv.Perm (Fin 3)) :
    net.IsPXAOutcome M W (X.submatrix σ id) A := by
  rcases h with ⟨hX, hA_mem, hA_min⟩; rw [mem_pxaOptimalPhaseMatrices_iff] at hX
  obtain ⟨P, hXP⟩ := hX
  refine ⟨(net.mem_pxaOptimalPhaseMatrices_iff M W _).mpr
    ⟨P.submatrix σ id, net.pxaOptimalPairs_permRows hXP σ⟩, ?_, ?_⟩ <;>
    rwa [net.feasibleSlice_permRows X σ]

/-! ### Online PXA-MPC formulation with fixed `X_old` -/

section FixedOld

variable {N_old N_new : ℕ}

private lemma isPhaseSelection_fromCols_iff (X_old : Matrix (Fin 3) (Fin N_old) ℝ)
    (X_new : Matrix (Fin 3) (Fin N_new) ℝ) :
    (Matrix.fromCols X_old X_new).submatrix id finSumFinEquiv.symm ∈
        phaseSelectionSet (N_old + N_new) ↔
      X_old ∈ phaseSelectionSet N_old ∧ X_new ∈ phaseSelectionSet N_new := by
  simp only [mem_phaseSelectionSet_iff, isPhaseSelection_iff]
  constructor
  · intro ⟨h01, hsum⟩
    refine ⟨⟨fun m i ↦ ?_, fun i ↦ ?_⟩, ⟨fun m i ↦ ?_, fun i ↦ ?_⟩⟩
    · simpa using h01 m (finSumFinEquiv (Sum.inl i))
    · simpa using hsum (finSumFinEquiv (Sum.inl i))
    · simpa using h01 m (finSumFinEquiv (Sum.inr i))
    · simpa using hsum (finSumFinEquiv (Sum.inr i))
  · rintro ⟨⟨h01_old, hsum_old⟩, ⟨h01_new, hsum_new⟩⟩
    refine ⟨fun m i ↦ ?_, fun i ↦ ?_⟩ <;>
      · obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
        cases s <;> simp [*]

/-- Feasible pairs `(X_new, P)` for the online PXA-MPC subproblem with connected EV phases
`X_old` fixed and incoming EV phases `X_new` concatenated via `Matrix.fromCols`. -/
def pxaFixedOldFeasiblePairs (net : ChargingNetwork (N_old + N_new) T)
    (M : Matrix (Fin T) (Fin K) ℝ) (W : Matrix (Fin (N_old + N_new)) (Fin K) ℝ)
    (X_old : Matrix (Fin 3) (Fin N_old) ℝ) :
    Set (Matrix (Fin 3) (Fin N_new) ℝ × Matrix (Fin 3) (Fin T) ℝ) :=
  {q | ((Matrix.fromCols X_old q.1).submatrix id finSumFinEquiv.symm, q.2) ∈
    net.pxaFeasiblePairs M W}

lemma pxaFixedOldFeasiblePairs_def (net : ChargingNetwork (N_old + N_new) T)
    (M : Matrix (Fin T) (Fin K) ℝ) (W : Matrix (Fin (N_old + N_new)) (Fin K) ℝ)
    (X_old : Matrix (Fin 3) (Fin N_old) ℝ) : net.pxaFixedOldFeasiblePairs M W X_old =
      {q | ((Matrix.fromCols X_old q.1).submatrix id finSumFinEquiv.symm, q.2) ∈
        net.pxaFeasiblePairs M W} := rfl

@[simp, grind =] lemma mem_pxaFixedOldFeasiblePairs_iff
    (net : ChargingNetwork (N_old + N_new) T) (M : Matrix (Fin T) (Fin K) ℝ)
    (W : Matrix (Fin (N_old + N_new)) (Fin K) ℝ) (X_old : Matrix (Fin 3) (Fin N_old) ℝ)
    (q : Matrix (Fin 3) (Fin N_new) ℝ × Matrix (Fin 3) (Fin T) ℝ) :
    q ∈ net.pxaFixedOldFeasiblePairs M W X_old ↔
      ((Matrix.fromCols X_old q.1).submatrix id finSumFinEquiv.symm, q.2) ∈
        net.pxaFeasiblePairs M W := .rfl

/-- Fixed-`X_new` slice of `ChargingNetwork.pxaFixedOldFeasiblePairs`. -/
def pxaFixedOldFeasibleSlice (net : ChargingNetwork (N_old + N_new) T)
    (M : Matrix (Fin T) (Fin K) ℝ) (W : Matrix (Fin (N_old + N_new)) (Fin K) ℝ)
    (X_old : Matrix (Fin 3) (Fin N_old) ℝ) (X_new : Matrix (Fin 3) (Fin N_new) ℝ) :
    Set (Matrix (Fin 3) (Fin T) ℝ) :=
  {P | (X_new, P) ∈ net.pxaFixedOldFeasiblePairs M W X_old}

lemma pxaFixedOldFeasibleSlice_def (net : ChargingNetwork (N_old + N_new) T)
    (M : Matrix (Fin T) (Fin K) ℝ) (W : Matrix (Fin (N_old + N_new)) (Fin K) ℝ)
    (X_old : Matrix (Fin 3) (Fin N_old) ℝ) (X_new : Matrix (Fin 3) (Fin N_new) ℝ) :
    net.pxaFixedOldFeasibleSlice M W X_old X_new = net.pxaFeasibleSlice M W
      ((Matrix.fromCols X_old X_new).submatrix id finSumFinEquiv.symm) := rfl

@[simp, grind =] lemma mem_pxaFixedOldFeasibleSlice_iff
    (net : ChargingNetwork (N_old + N_new) T) (M : Matrix (Fin T) (Fin K) ℝ)
    (W : Matrix (Fin (N_old + N_new)) (Fin K) ℝ) (X_old : Matrix (Fin 3) (Fin N_old) ℝ)
    (X_new : Matrix (Fin 3) (Fin N_new) ℝ) (P : Matrix (Fin 3) (Fin T) ℝ) :
    P ∈ net.pxaFixedOldFeasibleSlice M W X_old X_new ↔
      (X_new, P) ∈ net.pxaFixedOldFeasiblePairs M W X_old := .rfl

/-- Every fixed-`X_new` slice of the online PXA-MPC problem is compact. -/
theorem isCompact_pxaFixedOldFeasibleSlice (net : ChargingNetwork (N_old + N_new) T)
    (M : Matrix (Fin T) (Fin K) ℝ) (W : Matrix (Fin (N_old + N_new)) (Fin K) ℝ)
    (X_old : Matrix (Fin 3) (Fin N_old) ℝ) (X_new : Matrix (Fin 3) (Fin N_new) ℝ) :
    IsCompact (net.pxaFixedOldFeasibleSlice M W X_old X_new) := by
  rw [pxaFixedOldFeasibleSlice_def]; exact net.isCompact_pxaFeasibleSlice M W _

/-- Every fixed-`X_new` slice of the online PXA-MPC problem is convex. -/
theorem convex_pxaFixedOldFeasibleSlice (net : ChargingNetwork (N_old + N_new) T)
    (M : Matrix (Fin T) (Fin K) ℝ) (W : Matrix (Fin (N_old + N_new)) (Fin K) ℝ)
    (X_old : Matrix (Fin 3) (Fin N_old) ℝ) (X_new : Matrix (Fin 3) (Fin N_new) ℝ) :
    Convex ℝ (net.pxaFixedOldFeasibleSlice M W X_old X_new) := by
  rw [pxaFixedOldFeasibleSlice_def]; exact net.convex_pxaFeasibleSlice M W _

/-- When `X_old ∈ 𝒳_{N_old}`, `X_new ∈ 𝒳_{N_new}`, and `0 ≤ W`, the fixed-`X_new` online slice is
nonempty. -/
theorem pxaFixedOldFeasibleSlice_nonempty (net : ChargingNetwork (N_old + N_new) T)
    (M : Matrix (Fin T) (Fin K) ℝ) {W : Matrix (Fin (N_old + N_new)) (Fin K) ℝ}
    (hW : ∀ i k, 0 ≤ W i k) {X_old : Matrix (Fin 3) (Fin N_old) ℝ}
    (hX_old : X_old ∈ phaseSelectionSet N_old) {X_new : Matrix (Fin 3) (Fin N_new) ℝ}
    (hX_new : X_new ∈ phaseSelectionSet N_new) :
    (net.pxaFixedOldFeasibleSlice M W X_old X_new).Nonempty := by
  rw [pxaFixedOldFeasibleSlice_def]
  exact net.pxaFeasibleSlice_nonempty M hW
    ((isPhaseSelection_fromCols_iff X_old X_new).mpr ⟨hX_old, hX_new⟩)

/-- For `X_old ∈ 𝒳_{N_old}`, `X_new ∈ 𝒳_{N_new}`, and `0 ≤ W`, the fixed-`X_new` online slice
attains its minimum of `aggPhaseObj`. -/
theorem exists_isMinOn_pxaFixedOldFeasibleSlice (net : ChargingNetwork (N_old + N_new) T)
    (M : Matrix (Fin T) (Fin K) ℝ) {W : Matrix (Fin (N_old + N_new)) (Fin K) ℝ}
    (hW : ∀ i k, 0 ≤ W i k) {X_old : Matrix (Fin 3) (Fin N_old) ℝ}
    (hX_old : X_old ∈ phaseSelectionSet N_old) {X_new : Matrix (Fin 3) (Fin N_new) ℝ}
    (hX_new : X_new ∈ phaseSelectionSet N_new) :
    ∃ P ∈ net.pxaFixedOldFeasibleSlice M W X_old X_new,
      IsMinOn aggPhaseObj (net.pxaFixedOldFeasibleSlice M W X_old X_new) P :=
  (net.isCompact_pxaFixedOldFeasibleSlice M W X_old X_new).exists_isMinOn
    (net.pxaFixedOldFeasibleSlice_nonempty M hW hX_old hX_new) continuous_aggPhaseObj.continuousOn

/-- Optimal value of the online PXA-MPC problem with `X_old` fixed. -/
noncomputable def pxaFixedOldOptVal (net : ChargingNetwork (N_old + N_new) T)
    (M : Matrix (Fin T) (Fin K) ℝ) (W : Matrix (Fin (N_old + N_new)) (Fin K) ℝ)
    (X_old : Matrix (Fin 3) (Fin N_old) ℝ) : ℝ :=
  sInf (aggPhaseObj '' (Prod.snd '' net.pxaFixedOldFeasiblePairs M W X_old))

lemma pxaFixedOldOptVal_def (net : ChargingNetwork (N_old + N_new) T)
    (M : Matrix (Fin T) (Fin K) ℝ) (W : Matrix (Fin (N_old + N_new)) (Fin K) ℝ)
    (X_old : Matrix (Fin 3) (Fin N_old) ℝ) : net.pxaFixedOldOptVal M W X_old =
      sInf (aggPhaseObj '' (Prod.snd '' net.pxaFixedOldFeasiblePairs M W X_old)) := rfl

/-- Set of optimal pairs `(X_new*, P*)` for the online PXA-MPC problem with `X_old` fixed. -/
def pxaFixedOldOptimalPairs (net : ChargingNetwork (N_old + N_new) T)
    (M : Matrix (Fin T) (Fin K) ℝ) (W : Matrix (Fin (N_old + N_new)) (Fin K) ℝ)
    (X_old : Matrix (Fin 3) (Fin N_old) ℝ) :
    Set (Matrix (Fin 3) (Fin N_new) ℝ × Matrix (Fin 3) (Fin T) ℝ) :=
  {q ∈ net.pxaFixedOldFeasiblePairs M W X_old |
    IsMinOn (fun r ↦ aggPhaseObj r.2) (net.pxaFixedOldFeasiblePairs M W X_old) q}

@[simp, grind =] lemma mem_pxaFixedOldOptimalPairs_iff
    (net : ChargingNetwork (N_old + N_new) T) (M : Matrix (Fin T) (Fin K) ℝ)
    (W : Matrix (Fin (N_old + N_new)) (Fin K) ℝ) (X_old : Matrix (Fin 3) (Fin N_old) ℝ)
    (q : Matrix (Fin 3) (Fin N_new) ℝ × Matrix (Fin 3) (Fin T) ℝ) :
    q ∈ net.pxaFixedOldOptimalPairs M W X_old ↔ q ∈ net.pxaFixedOldFeasiblePairs M W X_old ∧
      IsMinOn (fun r ↦ aggPhaseObj r.2) (net.pxaFixedOldFeasiblePairs M W X_old) q := .rfl

/-- When `X_old ∈ 𝒳_{N_old}` and `0 ≤ W`, the online PXA-MPC problem admits an optimal pair
`(X_new*, P*)`. -/
theorem pxaFixedOldOptimalPairs_nonempty (net : ChargingNetwork (N_old + N_new) T)
    (M : Matrix (Fin T) (Fin K) ℝ) {W : Matrix (Fin (N_old + N_new)) (Fin K) ℝ}
    (hW : ∀ i k, 0 ≤ W i k) {X_old : Matrix (Fin 3) (Fin N_old) ℝ}
    (hX_old : X_old ∈ phaseSelectionSet N_old) :
    (net.pxaFixedOldOptimalPairs M W X_old).Nonempty := by
  obtain ⟨X_star, _, P_star, hP_mem, hP_min⟩ := exists_min_on_finite_phase_slices (N := N_new)
    (fun X_new P ↦ (X_new, P) ∈ net.pxaFixedOldFeasiblePairs M W X_old) aggPhaseObj
    fun X_new hX_new ↦ by
      obtain ⟨P, hP, hmin⟩ := net.exists_isMinOn_pxaFixedOldFeasibleSlice M hW hX_old hX_new
      exact ⟨P, hP, fun Q hQ ↦ hmin hQ⟩
  exact ⟨(X_star, P_star), hP_mem, fun r hr ↦
    hP_min r.1 ((isPhaseSelection_fromCols_iff X_old r.1).mp hr.1).2 r.2 hr⟩

/-- Fixing `X_old` can only increase the optimal value compared to optimizing over all
`X ∈ 𝒳_{N_old + N_new}`. -/
theorem pxaOptVal_le_pxaFixedOldOptVal (net : ChargingNetwork (N_old + N_new) T)
    (M : Matrix (Fin T) (Fin K) ℝ) {W : Matrix (Fin (N_old + N_new)) (Fin K) ℝ}
    (hW : ∀ i k, 0 ≤ W i k) {X_old : Matrix (Fin 3) (Fin N_old) ℝ}
    (hX_old : X_old ∈ phaseSelectionSet N_old) :
    net.pxaOptVal M W ≤ net.pxaFixedOldOptVal M W X_old := by
  obtain ⟨⟨X_new, P⟩, hopt⟩ := net.pxaFixedOldOptimalPairs_nonempty M hW hX_old
  have hval : net.pxaFixedOldOptVal M W X_old = aggPhaseObj P := by
    rw [pxaFixedOldOptVal_def]
    exact le_antisymm
      (csInf_le ⟨aggPhaseObj P, by rintro _ ⟨Q, ⟨r, hr, rfl⟩, rfl⟩; exact hopt.2 hr⟩
        ⟨P, ⟨(X_new, P), hopt.1, rfl⟩, rfl⟩)
      (le_csInf ⟨aggPhaseObj P, P, ⟨(X_new, P), hopt.1, rfl⟩, rfl⟩
        (by rintro _ ⟨Q, ⟨r, hr, rfl⟩, rfl⟩; exact hopt.2 hr))
  rw [hval]; exact net.pxaOptVal_le_aggPhaseObj_of_mem hopt.1

end FixedOld

end ChargingNetwork

/-! ### Online MPC EV-profile state update -/

/-- EV-profile matrix `D(t)` at time `t` given cumulative charged energy `chargedEnergy`:
`D(t)⁽¹⁾ = max(t, D⁽¹⁾)`, `D(t)⁽²⁾ = min(D⁽¹⁾ + D⁽²⁾ - t, D⁽²⁾)`, and
`D(t)⁽³⁾ = D⁽³⁾ - chargedEnergy`. -/
def mpcEVDemandAt {N : ℕ} (D : Matrix (Fin N) (Fin 3) ℝ) (t : ℝ)
    (chargedEnergy : Fin N → ℝ) : Matrix (Fin N) (Fin 3) ℝ :=
  Matrix.of fun i k ↦ match k.1 with
    | 0 => max t (D i 0) | 1 => min (D i 0 + D i 1 - t) (D i 1) | _ => D i 2 - chargedEnergy i

lemma mpcEVDemandAt_def {N : ℕ} (D : Matrix (Fin N) (Fin 3) ℝ) (t : ℝ)
    (chargedEnergy : Fin N → ℝ) : mpcEVDemandAt D t chargedEnergy = Matrix.of fun i k ↦
      match k.1 with
      | 0 => max t (D i 0) | 1 => min (D i 0 + D i 1 - t) (D i 1) | _ => D i 2 - chargedEnergy i :=
  rfl

@[simp, grind =] lemma mpcEVDemandAt_apply_zero {N : ℕ} (D : Matrix (Fin N) (Fin 3) ℝ) (t : ℝ)
    (chargedEnergy : Fin N → ℝ) (i : Fin N) :
    mpcEVDemandAt D t chargedEnergy i 0 = max t (D i 0) := rfl

@[simp, grind =] lemma mpcEVDemandAt_apply_one {N : ℕ} (D : Matrix (Fin N) (Fin 3) ℝ) (t : ℝ)
    (chargedEnergy : Fin N → ℝ) (i : Fin N) :
    mpcEVDemandAt D t chargedEnergy i 1 = min (D i 0 + D i 1 - t) (D i 1) := rfl

@[simp, grind =] lemma mpcEVDemandAt_apply_two {N : ℕ} (D : Matrix (Fin N) (Fin 3) ℝ) (t : ℝ)
    (chargedEnergy : Fin N → ℝ) (i : Fin N) :
    mpcEVDemandAt D t chargedEnergy i 2 = D i 2 - chargedEnergy i := rfl

/-- Single-step online MPC EV-profile state update advancing from `t` to `t + 1` with current-step
charging vector `A_col`:
`D'⁽¹⁾ = max(t + 1, D⁽¹⁾)`, `D'⁽²⁾ = min(D⁽¹⁾ + D⁽²⁾ - (t + 1), D⁽²⁾)`, and
`D'⁽³⁾ = D⁽³⁾ - A_col * deltaT`. -/
def mpcStepDemand {N : ℕ} (D : Matrix (Fin N) (Fin 3) ℝ) (t : ℝ) (A_col : Fin N → ℝ)
    (deltaT : ℝ) : Matrix (Fin N) (Fin 3) ℝ :=
  Matrix.of fun i k ↦ match k.1 with
    | 0 => max (t + 1) (D i 0) | 1 => min (D i 0 + D i 1 - (t + 1)) (D i 1)
    | _ => D i 2 - A_col i * deltaT

lemma mpcStepDemand_def {N : ℕ} (D : Matrix (Fin N) (Fin 3) ℝ) (t : ℝ) (A_col : Fin N → ℝ)
    (deltaT : ℝ) : mpcStepDemand D t A_col deltaT = Matrix.of fun i k ↦ match k.1 with
      | 0 => max (t + 1) (D i 0) | 1 => min (D i 0 + D i 1 - (t + 1)) (D i 1)
      | _ => D i 2 - A_col i * deltaT := rfl

@[simp, grind =] lemma mpcStepDemand_apply_zero {N : ℕ} (D : Matrix (Fin N) (Fin 3) ℝ) (t : ℝ)
    (A_col : Fin N → ℝ) (deltaT : ℝ) (i : Fin N) :
    mpcStepDemand D t A_col deltaT i 0 = max (t + 1) (D i 0) := rfl

@[simp, grind =] lemma mpcStepDemand_apply_one {N : ℕ} (D : Matrix (Fin N) (Fin 3) ℝ) (t : ℝ)
    (A_col : Fin N → ℝ) (deltaT : ℝ) (i : Fin N) :
    mpcStepDemand D t A_col deltaT i 1 = min (D i 0 + D i 1 - (t + 1)) (D i 1) := rfl

@[simp, grind =] lemma mpcStepDemand_apply_two {N : ℕ} (D : Matrix (Fin N) (Fin 3) ℝ) (t : ℝ)
    (A_col : Fin N → ℝ) (deltaT : ℝ) (i : Fin N) :
    mpcStepDemand D t A_col deltaT i 2 = D i 2 - A_col i * deltaT := rfl

/-- Departure time invariance under `Optimization.mpcStepDemand`: `a'_i + d'_i = a_i + d_i`. -/
theorem mpcStepDemand_departure_eq {N : ℕ} (D : Matrix (Fin N) (Fin 3) ℝ) (t : ℝ)
    (A_col : Fin N → ℝ) (deltaT : ℝ) (i : Fin N) :
    mpcStepDemand D t A_col deltaT i 0 + mpcStepDemand D t A_col deltaT i 1 = D i 0 + D i 1 := by
  simp only [mpcStepDemand_apply_zero, mpcStepDemand_apply_one]
  rcases le_total (D i 0) (t + 1) with hle | hle
  · rw [max_eq_left hle, min_eq_left (by linarith)]; ring
  · rw [max_eq_right hle, min_eq_right (by linarith)]

/-- Departure time invariance for `Optimization.mpcEVDemandAt`: `a_i(t) + d_i(t) = a_i + d_i`. -/
theorem mpcEVDemandAt_departure_eq {N : ℕ} (D : Matrix (Fin N) (Fin 3) ℝ) (t : ℝ)
    (chargedEnergy : Fin N → ℝ) (i : Fin N) :
    mpcEVDemandAt D t chargedEnergy i 0 + mpcEVDemandAt D t chargedEnergy i 1 = D i 0 + D i 1 := by
  simpa [mpcStepDemand_apply_zero, mpcStepDemand_apply_one] using
    mpcStepDemand_departure_eq D (t - 1) chargedEnergy 1 i

/-- Entrywise nonnegativity of `Optimization.mpcStepDemand` when `D` is nonnegative, each EV's
departure time is at least `t + 1`, and the energy charged does not exceed `D i 2`. -/
theorem mpcStepDemand_nonneg {N : ℕ} {D : Matrix (Fin N) (Fin 3) ℝ} (hD : ∀ i k, 0 ≤ D i k)
    {t : ℝ} (ht : ∀ i, t + 1 ≤ D i 0 + D i 1) {A_col : Fin N → ℝ} {deltaT : ℝ}
    (hA : ∀ i, A_col i * deltaT ≤ D i 2) (i : Fin N) (k : Fin 3) :
    0 ≤ mpcStepDemand D t A_col deltaT i k := by
  fin_cases k
  · change 0 ≤ mpcStepDemand D t A_col deltaT i 0
    rw [mpcStepDemand_apply_zero]; exact le_max_of_le_right (hD i 0)
  · change 0 ≤ mpcStepDemand D t A_col deltaT i 1
    rw [mpcStepDemand_apply_one]; exact le_min (sub_nonneg.mpr (ht i)) (hD i 1)
  · change 0 ≤ mpcStepDemand D t A_col deltaT i 2
    rw [mpcStepDemand_apply_two]; exact sub_nonneg.mpr (hA i)

/-- Applying `Optimization.mpcStepDemand` at time `t` to `Optimization.mpcEVDemandAt D t charged`
yields `Optimization.mpcEVDemandAt D (t + 1) (fun i ↦ charged i + A_col i * deltaT)`. -/
theorem mpcStepDemand_mpcEVDemandAt {N : ℕ} (D : Matrix (Fin N) (Fin 3) ℝ) (t : ℝ)
    (charged A_col : Fin N → ℝ) (deltaT : ℝ) :
    mpcStepDemand (mpcEVDemandAt D t charged) t A_col deltaT =
      mpcEVDemandAt D (t + 1) (fun i ↦ charged i + A_col i * deltaT) := by
  ext i k; fin_cases k
  · change max (t + 1) (max t (D i 0)) = max (t + 1) (D i 0)
    rw [← max_assoc, max_eq_left (by linarith : t ≤ t + 1)]
  · change min (mpcEVDemandAt D t charged i 0 + mpcEVDemandAt D t charged i 1 - (t + 1))
      (min (D i 0 + D i 1 - t) (D i 1)) = min (D i 0 + D i 1 - (t + 1)) (D i 1)
    rw [mpcEVDemandAt_departure_eq D t charged i, ← min_assoc,
      min_eq_left (by linarith : D i 0 + D i 1 - (t + 1) ≤ D i 0 + D i 1 - t)]
  · change (D i 2 - charged i) - A_col i * deltaT = D i 2 - (charged i + A_col i * deltaT); ring

/-- Iterated `k`-step EV-profile state trajectory starting from `D₀` at initial time `t₀` under
step charging vectors `A_cols`. -/
def mpcDemandTrajectory {N : ℕ} (D₀ : Matrix (Fin N) (Fin 3) ℝ) (t₀ : ℝ)
    (A_cols : ℕ → Fin N → ℝ) (deltaT : ℝ) : ℕ → Matrix (Fin N) (Fin 3) ℝ
  | 0 => D₀
  | k + 1 =>
    mpcStepDemand (mpcDemandTrajectory D₀ t₀ A_cols deltaT k) (t₀ + k) (A_cols k) deltaT

/-- Energy conservation for each EV across `k` MPC steps: remaining energy plus delivered energy
equals initial energy demand. -/
theorem mpc_energy_conservation {N : ℕ} (D₀ : Matrix (Fin N) (Fin 3) ℝ) (t₀ : ℝ)
    (A_cols : ℕ → Fin N → ℝ) (deltaT : ℝ) (k : ℕ) (i : Fin N) :
    mpcDemandTrajectory D₀ t₀ A_cols deltaT k i 2 +
        (∑ s ∈ Finset.range k, A_cols s i) * deltaT = D₀ i 2 := by
  induction k with
  | zero => simp [mpcDemandTrajectory]
  | succ k ih =>
    simp only [mpcDemandTrajectory, mpcStepDemand_apply_two, Finset.sum_range_succ, add_mul]
    linarith

/-- Total fleet energy conservation across `k` MPC steps. -/
theorem mpc_total_energy_conservation {N : ℕ} (D₀ : Matrix (Fin N) (Fin 3) ℝ) (t₀ : ℝ)
    (A_cols : ℕ → Fin N → ℝ) (deltaT : ℝ) (k : ℕ) :
    ∑ i : Fin N, mpcDemandTrajectory D₀ t₀ A_cols deltaT k i 2 +
        (∑ s ∈ Finset.range k, ∑ i : Fin N, A_cols s i) * deltaT = ∑ i : Fin N, D₀ i 2 := by
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin N)) = Finset.univ) fun i _ ↦
    mpc_energy_conservation D₀ t₀ A_cols deltaT k i
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum; rw [Finset.sum_comm] at hsum
  exact hsum

/-- Departure time invariance across `k` MPC steps. -/
theorem mpcDemandTrajectory_departure_eq {N : ℕ} (D₀ : Matrix (Fin N) (Fin 3) ℝ) (t₀ : ℝ)
    (A_cols : ℕ → Fin N → ℝ) (deltaT : ℝ) (k : ℕ) (i : Fin N) :
    mpcDemandTrajectory D₀ t₀ A_cols deltaT k i 0 +
        mpcDemandTrajectory D₀ t₀ A_cols deltaT k i 1 = D₀ i 0 + D₀ i 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [mpcDemandTrajectory]; rw [mpcStepDemand_departure_eq, ih]

/-- Closed-form identification of the MPC demand trajectory initialized at `mpcEVDemandAt D₀ t₀ 0`
with `mpcEVDemandAt D₀ (t₀ + k)`. -/
theorem mpcDemandTrajectory_eq_mpcEVDemandAt {N : ℕ} (D₀ : Matrix (Fin N) (Fin 3) ℝ) (t₀ : ℝ)
    (A_cols : ℕ → Fin N → ℝ) (deltaT : ℝ) (k : ℕ) :
    mpcDemandTrajectory (mpcEVDemandAt D₀ t₀ 0) t₀ A_cols deltaT k =
      mpcEVDemandAt D₀ (t₀ + k) (fun i ↦ (∑ s ∈ Finset.range k, A_cols s i) * deltaT) := by
  induction k with
  | zero => simp [mpcDemandTrajectory]; rfl
  | succ k ih =>
    simp only [mpcDemandTrajectory, ih, mpcStepDemand_mpcEVDemandAt]
    congr 1; · push_cast; ring
    · funext i; rw [Finset.sum_range_succ, add_mul]

end Papers.arxiv_2205_10499
