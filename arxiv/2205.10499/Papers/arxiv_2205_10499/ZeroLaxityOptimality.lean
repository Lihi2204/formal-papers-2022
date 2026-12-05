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

public import Papers.arxiv_2205_10499.SelectionMatrices

/-!
# Zero-Laxity Global Optimality and Ternary Branch-and-Bound Analysis

Formalization of Section V-B of
Zixin Ye, Tongxin Li, and Steven H. Low, *Towards Balanced Three-phase Charging: Phase Optimization
in Adaptive Charging Networks* (`arXiv:2205.10499v1`).

1. **Discrete zero-laxity condition**: `ChargingNetwork.IsDiscreteZeroLaxity` requires
   `Δ_T r_max ∑_j E_{i,j} ≤ e_i` for every EV `i`, which is necessary and sufficient for
   `chargerConstraint ⊆ demandConstraint`
   (`ChargingNetwork.chargerConstraint_subset_demandConstraint`). We also record the paper's
   literal condition `ChargingNetwork.IsPaperZeroLaxity` (`Δ_T r_max d_i = e_i`) and prove the
   bridge `ChargingNetwork.isDiscreteZeroLaxity_of_isPaperZeroLaxity`.
2. **Active-phase inverse allocation and global optimality**:
   `ChargingNetwork.activePhaseAlloc` splits aggregated phase power `P_{m,j}` equally among the
   *active* EVs assigned to phase `m` at time step `j` (`X_{m,i} = 1` and `E_{i,j} = 1`). Under
   `IsDiscreteZeroLaxity`, this lifts every optimal pair `(X, P*)` of the MISOCP relaxation `(P2)`
   with `(M, W) = (I_T, r_max E)` to an optimal primal pair `(X, A)` of `(P1)`, proving
   `pxaOptVal_P1_eq_optVal` (`p₂* = p₁*`) and
   `pxaOptimalPhaseMatrices_P1_eq_optimalPhaseMatrices` (`𝒳*_{PXA}(I_T, r_max E) = 𝒳*`).
3. **Ternary branch-and-bound tree and zero integrality gap**:
   `ChargingNetwork.bbNodeFeasiblePairs` and `ChargingNetwork.bbNodeOptVal` formalize the
   continuous SOCP relaxation at every node of the `3^N`-leaf ternary branch-and-bound tree. Under
   `IsDiscreteZeroLaxity` and full energy feasibility `p₁* Δ_T = -∑_i e_i`, we prove zero
   integrality gap at the root (`bbRootOptVal_eq_optVal`), non-pruning of every ancestor node on a
   trajectory to `X* ∈ 𝒳*` (`bbNodeOptVal_eq_optVal_of_agrees`), and exact global attainment across
   the ternary search tree (`iInf_bbLeafOptVal_eq_optVal`).
4. **Standing-assumption-compliant errata counterexamples**:
   `paperEq17Alloc_not_mem_chargerConstraint`, `counterexampleThm51_not_optimal`, and
   `counterexampleThm52_pxaOptVal_ne_optVal` exhibit concrete `ChargingNetwork` instances
   refuting the paper's unguarded Eq. (17) formula and Theorems 5.1–5.2 under `IsPaperZeroLaxity`.

## Main declarations

- `ChargingNetwork.IsPaperZeroLaxity`, `ChargingNetwork.IsDiscreteZeroLaxity`,
  `ChargingNetwork.chargerConstraint_subset_demandConstraint`,
  `ChargingNetwork.isDiscreteZeroLaxity_of_isPaperZeroLaxity`.
- `activePhaseCount`, `ChargingNetwork.activePhaseAlloc`, `ChargingNetwork.activePhaseAlloc_spec`,
  `ChargingNetwork.pxaOptVal_P1_eq_optVal`,
  `ChargingNetwork.pxaOptimalPhaseMatrices_P1_eq_optimalPhaseMatrices`.
- `continuousPhaseSet`, `ChargingNetwork.bbNodeFeasiblePairs`, `ChargingNetwork.bbNodeOptVal`,
  `ChargingNetwork.bbRootOptVal_eq_optVal`, `ChargingNetwork.bbNodeOptVal_eq_optVal_of_agrees`,
  `ChargingNetwork.iInf_bbLeafOptVal_eq_optVal`.
- `paperEq17Alloc`, `paperEq17Alloc_not_mem_chargerConstraint`, `counterexampleNet51`,
  `counterexampleThm51_not_optimal`, `counterexampleNet52`,
  `counterexampleThm52_pxaOptVal_ne_optVal`.

## Source correspondence

- `main.tex` (`arXiv:2205.10499v1`, Section V-B):
  `ChargingNetwork.IsDiscreteZeroLaxity`, `ChargingNetwork.activePhaseAlloc`,
  `ChargingNetwork.activePhaseAlloc_spec`, `ChargingNetwork.pxaOptVal_P1_eq_optVal`,
  `ChargingNetwork.pxaOptimalPhaseMatrices_P1_eq_optimalPhaseMatrices`,
  `ChargingNetwork.bbNodeFeasiblePairs`, `ChargingNetwork.bbRootOptVal_eq_optVal`,
  `ChargingNetwork.bbNodeOptVal_eq_optVal_of_agrees`, `ChargingNetwork.iInf_bbLeafOptVal_eq_optVal`.

## Formalization Notes

- **Notational slips in Section V-B (`main.tex`, lines 707, 711, 716, 728–732)**:
  1. Lines 707, 711, and 729 write $\Delta_T r_{\max} d_i = D_{(i)}$ where $D_{(i)}$ is the $i$-th
     row $[a_i, d_i, e_i]$ rather than the energy demand $D_{(i,3)} = e_i$.
  2. Line 716 writes $i \in \mathcal{T}, j \in \mathcal{N}$ with swapped indices for $A_{(i,j)}$
     ($i \in \mathcal{N}, j \in \mathcal{T}$).
  3. Lines 727, 729, and 732 write $\sum_{i=0}^{N} D_{(i,3)}$ (and transposed $D_{(3,i)}$ in
     line 732) for the $1$-indexed sum $\sum_{i=1}^{N} D_{(i,3)} = \sum_{i=1}^{N} e_i$.
- **Mathematical error in Eq. (17) (`\eqref{eqn:A_c}`, line 719)**:
  Dividing $P^*_{(m,j)}$ equally among all $n_m = \sum_{i=1}^{N} X_{(m,i)}$ EVs assigned to phase
  $m$ assigns positive power to absent EVs ($E_{(i,j)} = 0$) whenever an active EV and an inactive
  EV share phase $m$ with $P^*_{(m,j)} > 0$, violating $A \in \mathcal{C}_{\mathrm{r}}$. Formalized
  in `paperEq17Alloc_not_mem_chargerConstraint` and repaired by `ChargingNetwork.activePhaseAlloc`.
- **Mathematical error in Theorems 5.1 and 5.2 (`\label{thm:l0o}`,
  lines 711–733)**:
  Because $E_{(i,j)} = 1 \iff a_i \le j \le a_i + d_i$ (`\eqref{eqn:E}`) can have
  $\sum_{j=1}^{T} E_{(i,j)} > d_i$, the literal zero-laxity condition $\Delta_T r_{\max} d_i = e_i$
  does not imply
  $\mathcal{C}_{\mathrm{r}} = \mathcal{C}_{\mathrm{r}} \cap \mathcal{C}_{\mathrm{d}}$.
  - For Theorem 5.1, `counterexampleThm51_not_optimal` (`N = 4, T = 1`)
    exhibits an optimal phase selection $X$ of `(P2)` with $(M, W) = (I_1, r_{\max} E)$ that does
    not belong to $\mathcal{X}^*$.
  - For Theorem 5.2, `counterexampleThm52_pxaOptVal_ne_optVal` (`N = 1, T = 2`)
    satisfies both $\Delta_T r_{\max} d_i = e_i$ and $p^*_1 \Delta_T = -\sum_i e_i$, yet
    $p^*_2 = -2 \ne -1 = p^*_1$.
  - Both theorems hold sharply under `ChargingNetwork.IsDiscreteZeroLaxity`
    ($\Delta_T r_{\max} \sum_{j=1}^{T} E_{(i,j)} \le e_i$).
-/

@[expose] public section

namespace Papers.arxiv_2205_10499

open scoped BigOperators Matrix

/-! ### Discrete zero-laxity condition and constraint equivalence -/

namespace ChargingNetwork

variable {N T : ℕ}

/-- Literal zero-laxity condition stated in Section V-B of the paper:
`Δ_T * r_max * d_i = e_i` for every EV `i`. -/
def IsPaperZeroLaxity (net : ChargingNetwork N T) : Prop :=
  ∀ i : Fin N, net.deltaT * net.rMax * net.duration i = net.energyDemand i

lemma isPaperZeroLaxity_def (net : ChargingNetwork N T) :
    net.IsPaperZeroLaxity =
      (∀ i : Fin N, net.deltaT * net.rMax * net.duration i = net.energyDemand i) := rfl

@[simp, grind =] lemma isPaperZeroLaxity_iff (net : ChargingNetwork N T) :
    net.IsPaperZeroLaxity ↔
      ∀ i : Fin N, net.deltaT * net.rMax * net.duration i = net.energyDemand i := .rfl

/-- Discrete zero/negative-laxity condition ensuring that full-rate charging over all active
time steps in `Fin T` does not exceed any EV's energy demand:
`Δ_T * r_max * ∑ j, E_{i,j} ≤ e_i` for every EV `i`. -/
def IsDiscreteZeroLaxity (net : ChargingNetwork N T) : Prop :=
  ∀ i : Fin N,
    net.deltaT * net.rMax * (∑ j : Fin T, net.presenceMatrix i j) ≤ net.energyDemand i

lemma isDiscreteZeroLaxity_def (net : ChargingNetwork N T) :
    net.IsDiscreteZeroLaxity =
      (∀ i : Fin N,
        net.deltaT * net.rMax * (∑ j : Fin T, net.presenceMatrix i j) ≤ net.energyDemand i) :=
  rfl

@[simp, grind =] lemma isDiscreteZeroLaxity_iff (net : ChargingNetwork N T) :
    net.IsDiscreteZeroLaxity ↔
      ∀ i : Fin N,
        net.deltaT * net.rMax * (∑ j : Fin T, net.presenceMatrix i j) ≤ net.energyDemand i :=
  .rfl

/-- Whenever an EV's active discrete step count `∑ j, E_{i,j}` is at most its duration `d_i`,
the paper's literal zero-laxity condition implies `IsDiscreteZeroLaxity`. -/
theorem isDiscreteZeroLaxity_of_isPaperZeroLaxity (net : ChargingNetwork N T)
    (hp : net.IsPaperZeroLaxity)
    (hsteps : ∀ i : Fin N, ∑ j : Fin T, net.presenceMatrix i j ≤ net.duration i) :
    net.IsDiscreteZeroLaxity := by
  intro i
  calc
    net.deltaT * net.rMax * (∑ j : Fin T, net.presenceMatrix i j) ≤
        net.deltaT * net.rMax * net.duration i :=
      mul_le_mul_of_nonneg_left (hsteps i) (mul_nonneg net.deltaT_pos.le net.rMax_nonneg)
    _ = net.energyDemand i := hp i

/-- Under `IsDiscreteZeroLaxity`, every charger-feasible charging matrix automatically satisfies
the energy demand constraint (`𝒞_r ⊆ 𝒞_d`). -/
theorem chargerConstraint_subset_demandConstraint (net : ChargingNetwork N T)
    (hzl : net.IsDiscreteZeroLaxity) :
    net.chargerConstraint ⊆ net.demandConstraint := by
  intro A hA
  rw [mem_chargerConstraint_iff] at hA
  rw [mem_demandConstraint_iff]
  refine ⟨fun i j ↦ (hA i j).1, fun i ↦ ?_⟩
  calc
    (∑ j : Fin T, A i j) * net.deltaT ≤
        (∑ j : Fin T, net.rMax * net.presenceMatrix i j) * net.deltaT :=
      mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ (hA i j).2) net.deltaT_pos.le
    _ = net.deltaT * net.rMax * (∑ j : Fin T, net.presenceMatrix i j) := by
      rw [← Finset.mul_sum]; ring
    _ ≤ net.energyDemand i := hzl i

/-- Under `IsDiscreteZeroLaxity`, `𝒞_r ∩ 𝒞_d = 𝒞_r`. -/
theorem chargerConstraint_inter_demandConstraint_eq (net : ChargingNetwork N T)
    (hzl : net.IsDiscreteZeroLaxity) :
    net.chargerConstraint ∩ net.demandConstraint = net.chargerConstraint :=
  Set.inter_eq_left.mpr (net.chargerConstraint_subset_demandConstraint hzl)

end ChargingNetwork

/-! ### Active-phase inverse allocation and repaired Theorem 5.1 -/

/-- Number `n_{m,j} = ∑ i, X_{m,i} E_{i,j}` of EVs assigned to phase `m` that are present at
time step `j`. -/
def activePhaseCount {N T : ℕ} (X : Matrix (Fin 3) (Fin N) ℝ)
    (E : Matrix (Fin N) (Fin T) ℝ) (m : Fin 3) (j : Fin T) : ℝ :=
  ∑ i : Fin N, X m i * E i j

lemma activePhaseCount_def {N T : ℕ} (X : Matrix (Fin 3) (Fin N) ℝ)
    (E : Matrix (Fin N) (Fin T) ℝ) (m : Fin 3) (j : Fin T) :
    activePhaseCount X E m j = ∑ i : Fin N, X m i * E i j := rfl

@[simp, grind =] lemma activePhaseCount_apply {N T : ℕ} (X : Matrix (Fin 3) (Fin N) ℝ)
    (E : Matrix (Fin N) (Fin T) ℝ) (m : Fin 3) (j : Fin T) :
    activePhaseCount X E m j = ∑ i : Fin N, X m i * E i j := rfl

/-- `activePhaseCount X E m j` equals the `(m, j)` entry of `X * E`. -/
theorem activePhaseCount_eq_mul {N T : ℕ} (X : Matrix (Fin 3) (Fin N) ℝ)
    (E : Matrix (Fin N) (Fin T) ℝ) (m : Fin 3) (j : Fin T) :
    activePhaseCount X E m j = (X * E) m j := by
  simp [activePhaseCount_apply, Matrix.mul_apply]

/-- When `X` is a phase selection matrix and `0 ≤ E`, `activePhaseCount X E m j` is nonnegative. -/
theorem activePhaseCount_nonneg {N T : ℕ} {X : Matrix (Fin 3) (Fin N) ℝ}
    (hX : IsPhaseSelection X) {E : Matrix (Fin N) (Fin T) ℝ} (hE : ∀ i j, 0 ≤ E i j)
    (m : Fin 3) (j : Fin T) : 0 ≤ activePhaseCount X E m j :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hX.nonneg m i) (hE i j)

/-- When `X` is a phase selection matrix, `0 ≤ E`, `X m i = 1`, and `E i j = 1`, we have
`1 ≤ activePhaseCount X E m j`. -/
theorem one_le_activePhaseCount {N T : ℕ} {X : Matrix (Fin 3) (Fin N) ℝ}
    (hX : IsPhaseSelection X) {E : Matrix (Fin N) (Fin T) ℝ} (hE : ∀ i j, 0 ≤ E i j)
    {m : Fin 3} {i : Fin N} {j : Fin T} (hXmi : X m i = 1) (hEij : E i j = 1) :
    1 ≤ activePhaseCount X E m j := by
  rw [activePhaseCount_apply]
  calc
    (1 : ℝ) = X m i * E i j := by rw [hXmi, hEij, mul_one]
    _ ≤ ∑ i' : Fin N, X m i' * E i' j :=
      Finset.single_le_sum (fun i' _ ↦ mul_nonneg (hX.nonneg m i') (hE i' j))
        (Finset.mem_univ i)

namespace ChargingNetwork

variable {N T : ℕ}

/-- Active-phase inverse allocation `A ∈ ℝ^{N × T}` recovering individual EV charging powers from
an aggregated phase power matrix `P ∈ ℝ^{3 × T}`:
`A_{i,j} = P_{m,j} / activePhaseCount X E m j` when `X_{m,i} = 1` and `E_{i,j} = 1`, and `0`
otherwise. -/
noncomputable def activePhaseAlloc (net : ChargingNetwork N T) (X : Matrix (Fin 3) (Fin N) ℝ)
    (P : Matrix (Fin 3) (Fin T) ℝ) : Matrix (Fin N) (Fin T) ℝ :=
  Matrix.of fun i j ↦
    ∑ m : Fin 3,
      if X m i = 1 ∧ net.presenceMatrix i j = 1 then
        P m j / activePhaseCount X net.presenceMatrix m j
      else 0

lemma activePhaseAlloc_def (net : ChargingNetwork N T) (X : Matrix (Fin 3) (Fin N) ℝ)
    (P : Matrix (Fin 3) (Fin T) ℝ) :
    net.activePhaseAlloc X P = Matrix.of fun i j ↦
      ∑ m : Fin 3,
        if X m i = 1 ∧ net.presenceMatrix i j = 1 then
          P m j / activePhaseCount X net.presenceMatrix m j
        else 0 := rfl

@[simp, grind =] lemma activePhaseAlloc_apply (net : ChargingNetwork N T)
    (X : Matrix (Fin 3) (Fin N) ℝ) (P : Matrix (Fin 3) (Fin T) ℝ) (i : Fin N) (j : Fin T) :
    net.activePhaseAlloc X P i j =
      ∑ m : Fin 3,
        if X m i = 1 ∧ net.presenceMatrix i j = 1 then
          P m j / activePhaseCount X net.presenceMatrix m j
        else 0 := rfl

/-- Evaluation of `activePhaseAlloc` when EV `i` is assigned to phase `m` and is present at `j`. -/
theorem activePhaseAlloc_apply_of_active (net : ChargingNetwork N T)
    {X : Matrix (Fin 3) (Fin N) ℝ} (hX : IsPhaseSelection X) (P : Matrix (Fin 3) (Fin T) ℝ)
    {m : Fin 3} {i : Fin N} {j : Fin T} (hXmi : X m i = 1)
    (hEij : net.presenceMatrix i j = 1) :
    net.activePhaseAlloc X P i j = P m j / activePhaseCount X net.presenceMatrix m j := by
  rw [activePhaseAlloc_apply, Finset.sum_eq_single m]
  · simp only [hXmi, hEij, and_self, ↓reduceIte]
  · intro m' _ hm'
    have hne : X m' i ≠ 1 := fun h1 ↦
      hm' ((hX.existsUnique_eq_one i).unique h1 hXmi)
    simp only [hne, false_and, ↓reduceIte]
  · intro hm
    exact False.elim (hm (Finset.mem_univ m))

/-- Evaluation of `activePhaseAlloc` when EV `i` is absent at time step `j`. -/
theorem activePhaseAlloc_apply_of_not_present (net : ChargingNetwork N T)
    (X : Matrix (Fin 3) (Fin N) ℝ) (P : Matrix (Fin 3) (Fin T) ℝ) {i : Fin N} {j : Fin T}
    (hEij : net.presenceMatrix i j ≠ 1) :
    net.activePhaseAlloc X P i j = 0 := by
  rw [activePhaseAlloc_apply]
  exact Finset.sum_eq_zero fun m _ ↦ by simp only [hEij, and_false, ↓reduceIte]

/-- Key lifting lemma for `(M, W) = (I_T, r_max E)`: every feasible pair `(X, P) ∈ pxaRelaxationP1`
lifts via `A = net.activePhaseAlloc X P` to a charger- and network-feasible pair `(X, A)` with
`X * A = P` and `chargingObj A = aggPhaseObj P`. -/
theorem activePhaseAlloc_spec (net : ChargingNetwork N T)
    {X : Matrix (Fin 3) (Fin N) ℝ} {P : Matrix (Fin 3) (Fin T) ℝ}
    (hp : (X, P) ∈ net.pxaRelaxationP1) :
    let A := net.activePhaseAlloc X P
    A ∈ net.chargerConstraint ∧
    X * A = P ∧
    (X, A) ∈ net.networkConstraint ∧
    chargingObj A = aggPhaseObj P := by
  rw [mem_pxaRelaxationP1_iff, mem_pxaFeasiblePairs_iff] at hp
  rcases hp with ⟨hX_mem, hP_soc, hPM⟩
  have hX : IsPhaseSelection X := (mem_phaseSelectionSet_iff X).mp hX_mem
  have hPM' : ∀ m j, P m j ≤ activePhaseCount X net.presenceMatrix m j * net.rMax := by
    intro m j
    have h1 := hPM m j
    rw [Matrix.mul_one] at h1
    have h2 : (X * (net.rMax • net.presenceMatrix)) m j =
        activePhaseCount X net.presenceMatrix m j * net.rMax := by
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, activePhaseCount_apply,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rwa [h2] at h1
  have hA_cr : net.activePhaseAlloc X P ∈ net.chargerConstraint := by
    intro i j
    rcases net.presenceMatrix_eq_zero_or_one i j with hE0 | hE1
    · rw [net.activePhaseAlloc_apply_of_not_present X P (by rw [hE0]; norm_num), hE0, mul_zero]
      exact ⟨le_refl 0, le_refl 0⟩
    · obtain ⟨m, hm, _⟩ := hX.existsUnique_eq_one i
      rw [net.activePhaseAlloc_apply_of_active hX P hm hE1, hE1, mul_one]
      have hcnt : 1 ≤ activePhaseCount X net.presenceMatrix m j :=
        one_le_activePhaseCount hX net.presenceMatrix_nonneg hm hE1
      have hcnt_pos : 0 < activePhaseCount X net.presenceMatrix m j := by linarith
      refine ⟨div_nonneg (hP_soc.1 m j) hcnt_pos.le, ?_⟩
      rw [div_le_iff₀ hcnt_pos, mul_comm]
      exact hPM' m j
  have hXA : X * net.activePhaseAlloc X P = P := by
    ext m j
    rw [Matrix.mul_apply]
    have hterm : ∀ i : Fin N,
        X m i * net.activePhaseAlloc X P i j =
          (X m i * net.presenceMatrix i j) *
            (P m j / activePhaseCount X net.presenceMatrix m j) := by
      intro i
      rcases hX.1 m i with hX0 | hX1
      · simp [hX0]
      · rcases net.presenceMatrix_eq_zero_or_one i j with hE0 | hE1
        · rw [net.activePhaseAlloc_apply_of_not_present X P (by rw [hE0]; norm_num), hE0]
          ring
        · rw [net.activePhaseAlloc_apply_of_active hX P hX1 hE1, hX1, hE1]
          ring
    simp_rw [hterm]
    rw [← Finset.sum_mul]
    change activePhaseCount X net.presenceMatrix m j *
        (P m j / activePhaseCount X net.presenceMatrix m j) = P m j
    by_cases hcnt0 : activePhaseCount X net.presenceMatrix m j = 0
    · have hP0 : P m j = 0 := by
        have h := hPM' m j
        rw [hcnt0, zero_mul] at h
        exact le_antisymm h (hP_soc.1 m j)
      simp [hP0]
    · exact mul_div_cancel₀ (P m j) hcnt0
  have hA_soc : (X, net.activePhaseAlloc X P) ∈ net.networkConstraint := by
    refine ⟨⟨hX_mem, fun i j ↦ (hA_cr i j).1⟩, fun k j ↦ ?_⟩
    rw [hXA]
    exact hP_soc.2 k j
  have hobj : chargingObj (net.activePhaseAlloc X P) = aggPhaseObj P := by
    rw [← aggPhaseObj_mul hX, hXA]
  exact ⟨hA_cr, hXA, hA_soc, hobj⟩

/-- Under `IsDiscreteZeroLaxity`, every feasible pair `(X, P) ∈ pxaRelaxationP1` lifts to a
primal feasible pair `(X, net.activePhaseAlloc X P) ∈ net.feasiblePairs`. -/
theorem activePhaseAlloc_mem_feasiblePairs (net : ChargingNetwork N T)
    (hzl : net.IsDiscreteZeroLaxity)
    {X : Matrix (Fin 3) (Fin N) ℝ} {P : Matrix (Fin 3) (Fin T) ℝ}
    (hp : (X, P) ∈ net.pxaRelaxationP1) :
    (X, net.activePhaseAlloc X P) ∈ net.feasiblePairs := by
  obtain ⟨hA_cr, _, hA_soc, _⟩ := net.activePhaseAlloc_spec hp
  exact ⟨hp.1, ⟨hA_cr, net.chargerConstraint_subset_demandConstraint hzl hA_cr⟩, hA_soc⟩

/-- Every primal feasible pair `(X, A) ∈ net.feasiblePairs` maps to `(X, X * A) ∈ pxaRelaxationP1`.
-/
theorem mul_mem_pxaRelaxationP1_of_mem_feasiblePairs (net : ChargingNetwork N T)
    {X : Matrix (Fin 3) (Fin N) ℝ} {A : Matrix (Fin N) (Fin T) ℝ}
    (hp : (X, A) ∈ net.feasiblePairs) :
    (X, X * A) ∈ net.pxaRelaxationP1 :=
  net.pxaRelaxationP3_subset_pxaRelaxationP1
    (net.mul_mem_pxaRelaxationP3_of_mem_feasiblePairs hp)

/-- **Repaired Theorem 5.1, Part 1 (Optimal Value Equality)**:
Under `IsDiscreteZeroLaxity`, the optimal value `p₂*` of the MISOCP phase relaxation `(P2)`
with `(M, W) = (I_T, r_max E)` equals the primal optimal value `p₁*` of `(P1)`. -/
theorem pxaOptVal_P1_eq_optVal (net : ChargingNetwork N T) (hzl : net.IsDiscreteZeroLaxity) :
    net.pxaOptVal (1 : Matrix (Fin T) (Fin T) ℝ) (net.rMax • net.presenceMatrix) = net.optVal := by
  apply le_antisymm
  · exact (net.pxaOptVal_P1_le_P3).trans net.pxaOptVal_P3_le_optVal
  · have hW : ∀ i j, 0 ≤ (net.rMax • net.presenceMatrix) i j := fun i j ↦
      mul_nonneg net.rMax_nonneg (net.presenceMatrix_nonneg i j)
    obtain ⟨⟨X, P⟩, hopt2⟩ :=
      net.pxaOptimalPairs_nonempty (1 : Matrix (Fin T) (Fin T) ℝ) hW
    obtain ⟨⟨X_star, A_star⟩, hopt1⟩ := net.optimalPairs_nonempty
    have hfeas1 := net.activePhaseAlloc_mem_feasiblePairs hzl hopt2.1
    obtain ⟨_, _, _, hobj⟩ := net.activePhaseAlloc_spec hopt2.1
    rw [net.optVal_eq_chargingObj_of_mem_optimalPairs hopt1,
      net.pxaOptVal_eq_aggPhaseObj_of_mem_pxaOptimalPairs hopt2, ← hobj]
    exact hopt1.2 hfeas1

/-- **Repaired Theorem 5.1, Part 2 (Optimal Pair Lifting)**:
Under `IsDiscreteZeroLaxity`, if `(X, P)` is optimal for `(P2)` with `(M, W) = (I_T, r_max E)`,
then `(X, net.activePhaseAlloc X P)` is optimal for `(P1)`. -/
theorem activePhaseAlloc_mem_optimalPairs (net : ChargingNetwork N T)
    (hzl : net.IsDiscreteZeroLaxity)
    {X : Matrix (Fin 3) (Fin N) ℝ} {P : Matrix (Fin 3) (Fin T) ℝ}
    (hp : (X, P) ∈ net.pxaOptimalPairs (1 : Matrix (Fin T) (Fin T) ℝ)
      (net.rMax • net.presenceMatrix)) :
    (X, net.activePhaseAlloc X P) ∈ net.optimalPairs := by
  refine ⟨net.activePhaseAlloc_mem_feasiblePairs hzl hp.1, fun q hq ↦ ?_⟩
  obtain ⟨_, _, _, hobj⟩ := net.activePhaseAlloc_spec hp.1
  have hqX : IsPhaseSelection q.1 := (mem_phaseSelectionSet_iff q.1).mp hq.1
  have hq2 := net.mul_mem_pxaRelaxationP1_of_mem_feasiblePairs hq
  change chargingObj (net.activePhaseAlloc X P) ≤ chargingObj q.2
  rw [hobj, ← aggPhaseObj_mul hqX]
  exact hp.2 hq2

/-- **Repaired Theorem 5.1, Part 3 (Exact Optimal Phase Equivalence)**:
Under `IsDiscreteZeroLaxity`, the optimal phase selection matrices of `(P2)` with
`(M, W) = (I_T, r_max E)` coincide with `𝒳* = net.optimalPhaseMatrices`. -/
theorem pxaOptimalPhaseMatrices_P1_eq_optimalPhaseMatrices (net : ChargingNetwork N T)
    (hzl : net.IsDiscreteZeroLaxity) :
    net.pxaOptimalPhaseMatrices (1 : Matrix (Fin T) (Fin T) ℝ) (net.rMax • net.presenceMatrix) =
      net.optimalPhaseMatrices := by
  ext X
  simp only [mem_pxaOptimalPhaseMatrices_iff, mem_optimalPhaseMatrices_iff]
  constructor
  · rintro ⟨P, hXP⟩
    exact ⟨net.activePhaseAlloc X P, net.activePhaseAlloc_mem_optimalPairs hzl hXP⟩
  · rintro ⟨A, hXA⟩
    refine ⟨X * A, net.mul_mem_pxaRelaxationP1_of_mem_feasiblePairs hXA.1, fun q hq ↦ ?_⟩
    have hX : IsPhaseSelection X := (mem_phaseSelectionSet_iff X).mp hXA.1.1
    change aggPhaseObj (X * A) ≤ aggPhaseObj q.2
    rw [aggPhaseObj_mul hX]
    obtain ⟨_, _, _, hobj⟩ := net.activePhaseAlloc_spec hq
    rw [← hobj]
    exact hXA.2 (net.activePhaseAlloc_mem_feasiblePairs hzl hq)

end ChargingNetwork

/-! ### Ternary branch-and-bound tree and repaired Theorem 5.2 -/

/-- Continuous phase-simplex relaxation `𝒳_rel = {X ∈ ℝ_+^{3 × N} | ∀ i, ∑ m, X_{m,i} = 1}`. -/
def continuousPhaseSet (N : ℕ) : Set (Matrix (Fin 3) (Fin N) ℝ) :=
  {X | (∀ m i, 0 ≤ X m i) ∧ ∀ i, ∑ m : Fin 3, X m i = 1}

lemma continuousPhaseSet_def (N : ℕ) :
    continuousPhaseSet N = {X | (∀ m i, 0 ≤ X m i) ∧ ∀ i, ∑ m : Fin 3, X m i = 1} := rfl

@[simp, grind =] lemma mem_continuousPhaseSet_iff {N : ℕ} (X : Matrix (Fin 3) (Fin N) ℝ) :
    X ∈ continuousPhaseSet N ↔ (∀ m i, 0 ≤ X m i) ∧ ∀ i, ∑ m : Fin 3, X m i = 1 := .rfl

/-- Every discrete phase selection matrix belongs to `continuousPhaseSet N`. -/
theorem phaseSelectionSet_subset_continuousPhaseSet (N : ℕ) :
    phaseSelectionSet N ⊆ continuousPhaseSet N := by
  intro X hX
  have hX' : IsPhaseSelection X := (mem_phaseSelectionSet_iff X).mp hX
  exact ⟨fun m i ↦ hX'.nonneg m i, hX'.2⟩

namespace ChargingNetwork

variable {N T : ℕ}

/-- Feasible set of `(X, P)` for the continuous SOCP relaxation at a ternary branch-and-bound
tree node specified by a partial phase assignment `assigned : Fin N → Option (Fin 3)`. -/
def bbNodeFeasiblePairs (net : ChargingNetwork N T) (assigned : Fin N → Option (Fin 3)) :
    Set (Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin T) ℝ) :=
  {p | p.1 ∈ continuousPhaseSet N ∧
    (∀ i p_idx, assigned i = some p_idx → ∀ m : Fin 3, p.1 m i = if m = p_idx then 1 else 0) ∧
    p.2 ∈ net.pxaNetworkConstraint ∧
    ∀ m j, (p.2 * (1 : Matrix (Fin T) (Fin T) ℝ)) m j ≤
      (p.1 * (net.rMax • net.presenceMatrix)) m j}

lemma bbNodeFeasiblePairs_def (net : ChargingNetwork N T) (assigned : Fin N → Option (Fin 3)) :
    net.bbNodeFeasiblePairs assigned =
      {p | p.1 ∈ continuousPhaseSet N ∧
        (∀ i p_idx, assigned i = some p_idx → ∀ m : Fin 3, p.1 m i = if m = p_idx then 1 else 0) ∧
        p.2 ∈ net.pxaNetworkConstraint ∧
        ∀ m j, (p.2 * (1 : Matrix (Fin T) (Fin T) ℝ)) m j ≤
          (p.1 * (net.rMax • net.presenceMatrix)) m j} := rfl

@[simp, grind =] lemma mem_bbNodeFeasiblePairs_iff (net : ChargingNetwork N T)
    (assigned : Fin N → Option (Fin 3))
    (p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin T) ℝ) :
    p ∈ net.bbNodeFeasiblePairs assigned ↔
      p.1 ∈ continuousPhaseSet N ∧
      (∀ i p_idx, assigned i = some p_idx → ∀ m : Fin 3, p.1 m i = if m = p_idx then 1 else 0) ∧
      p.2 ∈ net.pxaNetworkConstraint ∧
      ∀ m j, (p.2 * (1 : Matrix (Fin T) (Fin T) ℝ)) m j ≤
        (p.1 * (net.rMax • net.presenceMatrix)) m j := .rfl

/-- Continuous SOCP relaxation optimal value (bounding criterion) at ternary branch-and-bound
node `assigned`. -/
noncomputable def bbNodeOptVal (net : ChargingNetwork N T) (assigned : Fin N → Option (Fin 3)) :
    ℝ :=
  sInf (aggPhaseObj '' (Prod.snd '' net.bbNodeFeasiblePairs assigned))

lemma bbNodeOptVal_def (net : ChargingNetwork N T) (assigned : Fin N → Option (Fin 3)) :
    net.bbNodeOptVal assigned =
      sInf (aggPhaseObj '' (Prod.snd '' net.bbNodeFeasiblePairs assigned)) := rfl

/-- Every discrete feasible pair `(X, P) ∈ net.pxaRelaxationP1` is feasible at every ternary
branch-and-bound node `assigned` consistent with `X`. -/
theorem mem_bbNodeFeasiblePairs_of_mem_pxaRelaxationP1 (net : ChargingNetwork N T)
    {assigned : Fin N → Option (Fin 3)}
    {X : Matrix (Fin 3) (Fin N) ℝ} {P : Matrix (Fin 3) (Fin T) ℝ}
    (hp : (X, P) ∈ net.pxaRelaxationP1)
    (hagrees : ∀ i p_idx, assigned i = some p_idx → X p_idx i = 1) :
    (X, P) ∈ net.bbNodeFeasiblePairs assigned := by
  rw [mem_pxaRelaxationP1_iff, mem_pxaFeasiblePairs_iff] at hp
  rcases hp with ⟨hX_mem, hP_soc, hPM⟩
  have hX : IsPhaseSelection X := (mem_phaseSelectionSet_iff X).mp hX_mem
  refine ⟨phaseSelectionSet_subset_continuousPhaseSet N hX_mem, ?_, hP_soc, hPM⟩
  intro i p_idx hassign m
  have hp1 : X p_idx i = 1 := hagrees i p_idx hassign
  by_cases hm : m = p_idx
  · subst hm; simp [hp1]
  · simp only [hm, ↓reduceIte]
    rcases hX.1 m i with h0 | h1
    · exact h0
    · exfalso; exact hm ((hX.existsUnique_eq_one i).unique h1 hp1)

/-- At a ternary leaf node `assigned = fun i ↦ some (φ i)`, the feasible set consists exactly of
the single discrete phase selection `X_φ = (phaseSelectionEquiv N).symm φ` paired with its
feasible `P`-slice. -/
theorem mem_bbNodeFeasiblePairs_leaf_iff (net : ChargingNetwork N T) (φ : Fin N → Fin 3)
    (p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin T) ℝ) :
    p ∈ net.bbNodeFeasiblePairs (fun i ↦ some (φ i)) ↔
      p.1 = ((phaseSelectionEquiv N).symm φ).1 ∧ p ∈ net.pxaRelaxationP1 := by
  constructor
  · rintro ⟨_, hfix, hP_soc, hPM⟩
    have hp1 : p.1 = ((phaseSelectionEquiv N).symm φ).1 := by
      ext m i
      simpa [phaseSelectionEquiv_symm_apply] using hfix i (φ i) rfl m
    refine ⟨hp1, ?_, hP_soc, hPM⟩
    rw [hp1]
    exact ((phaseSelectionEquiv N).symm φ).2
  · rintro ⟨hp1, hp_rel⟩
    rcases p with ⟨X, P⟩
    dsimp only at hp1
    refine net.mem_bbNodeFeasiblePairs_of_mem_pxaRelaxationP1 hp_rel fun i p_idx hassign ↦ ?_
    injection hassign with hφ
    subst hφ
    rw [hp1]
    simp

/-- Child-node monotonicity in the ternary branch-and-bound tree: refining `assigned₂` to
`assigned₁` shrinks the feasible set and increases the node relaxation lower bound. -/
theorem bbNodeOptVal_le_of_refines (net : ChargingNetwork N T)
    {assigned₁ assigned₂ : Fin N → Option (Fin 3)}
    (href : ∀ i p_idx, assigned₂ i = some p_idx → assigned₁ i = some p_idx)
    (hne : (net.bbNodeFeasiblePairs assigned₁).Nonempty) :
    net.bbNodeOptVal assigned₂ ≤ net.bbNodeOptVal assigned₁ := by
  have hsub : net.bbNodeFeasiblePairs assigned₁ ⊆ net.bbNodeFeasiblePairs assigned₂ :=
    fun p hp ↦ ⟨hp.1, fun i idx h2 ↦ hp.2.1 i idx (href i idx h2), hp.2.2⟩
  rw [bbNodeOptVal_def, bbNodeOptVal_def]
  refine le_csInf ?_ ?_
  · obtain ⟨p, hp⟩ := hne
    exact ⟨aggPhaseObj p.2, p.2, ⟨p, hp, rfl⟩, rfl⟩
  · rintro y ⟨P, ⟨p, hp, rfl⟩, rfl⟩
    refine csInf_le ⟨-(3 * (T : ℝ) * net.c1), ?_⟩ ⟨p.2, ⟨p, hsub hp, rfl⟩, rfl⟩
    rintro z ⟨Q, ⟨q, hq, rfl⟩, rfl⟩
    rw [aggPhaseObj_apply]
    have hbound : ∑ m : Fin 3, ∑ j : Fin T, q.2 m j ≤ 3 * (T : ℝ) * net.c1 := by
      calc
        ∑ m : Fin 3, ∑ j : Fin T, q.2 m j ≤ ∑ _m : Fin 3, ∑ _j : Fin T, net.c1 :=
          Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun j _ ↦
            net.le_c1_of_mem_pxaNetworkConstraint hq.2.2.1 m j
        _ = 3 * (T : ℝ) * net.c1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat]
          ring
    linarith

/-- Universal lower bound on `aggPhaseObj P` for any `(X, P)` feasible in any ternary
branch-and-bound node relaxation:
`-(r_max * ∑ i, ∑ j, E_{i,j}) ≤ aggPhaseObj P`. -/
theorem bbNode_aggPhaseObj_ge (net : ChargingNetwork N T)
    {assigned : Fin N → Option (Fin 3)}
    {X : Matrix (Fin 3) (Fin N) ℝ} {P : Matrix (Fin 3) (Fin T) ℝ}
    (hp : (X, P) ∈ net.bbNodeFeasiblePairs assigned) :
    -(net.rMax * ∑ i : Fin N, ∑ j : Fin T, net.presenceMatrix i j) ≤ aggPhaseObj P := by
  rcases hp with ⟨hX_rel, _, _, hPM⟩
  rw [aggPhaseObj_apply, neg_le_neg_iff]
  have hsum : ∑ m : Fin 3, ∑ j : Fin T, P m j ≤
      ∑ m : Fin 3, ∑ j : Fin T, (X * (net.rMax • net.presenceMatrix)) m j := by
    refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have h1 := hPM m j
    rwa [Matrix.mul_one] at h1
  have hrhs : ∑ m : Fin 3, ∑ j : Fin T, (X * (net.rMax • net.presenceMatrix)) m j =
      net.rMax * ∑ i : Fin N, ∑ j : Fin T, net.presenceMatrix i j := by
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    calc
      ∑ m : Fin 3, ∑ j : Fin T, ∑ i : Fin N, X m i * (net.rMax * net.presenceMatrix i j) =
          ∑ j : Fin T, ∑ m : Fin 3, ∑ i : Fin N,
            X m i * (net.rMax * net.presenceMatrix i j) := Finset.sum_comm
      _ = ∑ j : Fin T, ∑ i : Fin N,
            (∑ m : Fin 3, X m i) * (net.rMax * net.presenceMatrix i j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ i : Fin N, ∑ j : Fin T,
            (∑ m : Fin 3, X m i) * (net.rMax * net.presenceMatrix i j) := Finset.sum_comm
      _ = ∑ i : Fin N, ∑ j : Fin T, net.rMax * net.presenceMatrix i j := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hX_rel.2 i, one_mul]
      _ = net.rMax * ∑ i : Fin N, ∑ j : Fin T, net.presenceMatrix i j := by
        simp_rw [← Finset.mul_sum]
  exact hsum.trans_eq hrhs

/-- Under `IsDiscreteZeroLaxity` and full energy feasibility `p₁* Δ_T = -∑_i e_i`, the primal
optimal value `p₁*` equals `-(∑_i e_i) / Δ_T` and bounds every node relaxation objective from
below. -/
theorem bbNode_aggPhaseObj_ge_optVal (net : ChargingNetwork N T)
    (hzl : net.IsDiscreteZeroLaxity)
    (hfull : net.optVal * net.deltaT = -∑ i : Fin N, net.energyDemand i)
    {assigned : Fin N → Option (Fin 3)}
    {X : Matrix (Fin 3) (Fin N) ℝ} {P : Matrix (Fin 3) (Fin T) ℝ}
    (hp : (X, P) ∈ net.bbNodeFeasiblePairs assigned) :
    net.optVal ≤ aggPhaseObj P := by
  have h1 := net.bbNode_aggPhaseObj_ge hp
  have h1' : -(net.deltaT * (net.rMax * ∑ i : Fin N, ∑ j : Fin T, net.presenceMatrix i j)) ≤
      aggPhaseObj P * net.deltaT := by
    nlinarith [net.deltaT_pos]
  have h2 : net.deltaT * (net.rMax * ∑ i : Fin N, ∑ j : Fin T, net.presenceMatrix i j) ≤
      ∑ i : Fin N, net.energyDemand i := by
    calc
      net.deltaT * (net.rMax * ∑ i : Fin N, ∑ j : Fin T, net.presenceMatrix i j) =
          ∑ i : Fin N, net.deltaT * net.rMax * (∑ j : Fin T, net.presenceMatrix i j) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i : Fin N, net.energyDemand i := Finset.sum_le_sum fun i _ ↦ hzl i
  have hopt_eq : net.optVal = -(∑ i : Fin N, net.energyDemand i) / net.deltaT :=
    eq_div_of_mul_eq net.deltaT_pos.ne' hfull
  rw [hopt_eq, div_le_iff₀ net.deltaT_pos]
  linarith

/-- **Repaired Theorem 5.2, Part 1 (Non-Pruning & Zero Integrality Gap)**:
Suppose `IsDiscreteZeroLaxity` and `p₁* Δ_T = -∑_i e_i`. For any optimal primal solution
`(X*, A*) ∈ net.optimalPairs` and any ternary branch-and-bound node `assigned` consistent with
`X*`, `(X*, X* * A*)` is an integral optimal solution of the node's continuous SOCP relaxation
and `net.bbNodeOptVal assigned = net.optVal` (so the trajectory toward `X*` is never pruned). -/
theorem bbNodeOptVal_eq_optVal_of_agrees (net : ChargingNetwork N T)
    (hzl : net.IsDiscreteZeroLaxity)
    (hfull : net.optVal * net.deltaT = -∑ i : Fin N, net.energyDemand i)
    {X_star : Matrix (Fin 3) (Fin N) ℝ} {A_star : Matrix (Fin N) (Fin T) ℝ}
    (hopt : (X_star, A_star) ∈ net.optimalPairs)
    {assigned : Fin N → Option (Fin 3)}
    (hagrees : ∀ i p_idx, assigned i = some p_idx → X_star p_idx i = 1) :
    IsMinOn (fun q ↦ aggPhaseObj q.2) (net.bbNodeFeasiblePairs assigned) (X_star, X_star * A_star) ∧
    net.bbNodeOptVal assigned = net.optVal := by
  have hX_star : IsPhaseSelection X_star := (mem_phaseSelectionSet_iff X_star).mp hopt.1.1
  have hfeas_node : (X_star, X_star * A_star) ∈ net.bbNodeFeasiblePairs assigned :=
    net.mem_bbNodeFeasiblePairs_of_mem_pxaRelaxationP1
      (net.mul_mem_pxaRelaxationP1_of_mem_feasiblePairs hopt.1) hagrees
  have hobj_star : aggPhaseObj (X_star * A_star) = net.optVal := by
    rw [aggPhaseObj_mul hX_star, ← net.optVal_eq_chargingObj_of_mem_optimalPairs hopt]
  have hmin : IsMinOn (fun q ↦ aggPhaseObj q.2) (net.bbNodeFeasiblePairs assigned)
      (X_star, X_star * A_star) := by
    intro q hq
    change aggPhaseObj (X_star * A_star) ≤ aggPhaseObj q.2
    rw [hobj_star]
    exact net.bbNode_aggPhaseObj_ge_optVal hzl hfull hq
  have hval : net.bbNodeOptVal assigned = net.optVal := by
    rw [bbNodeOptVal_def, ← hobj_star]
    apply le_antisymm
    · refine csInf_le ⟨aggPhaseObj (X_star * A_star), ?_⟩
        ⟨X_star * A_star, ⟨(X_star, X_star * A_star), hfeas_node, rfl⟩, rfl⟩
      rintro y ⟨P, ⟨q, hq, rfl⟩, rfl⟩
      exact hmin hq
    · refine le_csInf
        ⟨aggPhaseObj (X_star * A_star), X_star * A_star,
          ⟨(X_star, X_star * A_star), hfeas_node, rfl⟩, rfl⟩ ?_
      rintro y ⟨P, ⟨q, hq, rfl⟩, rfl⟩
      exact hmin hq
  exact ⟨hmin, hval⟩

/-- **Repaired Theorem 5.2, Part 2 (Root Continuous Relaxation Tightness)**:
At the root node `assigned = fun _ ↦ none`, `net.bbNodeOptVal (fun _ ↦ none) = net.optVal`. -/
theorem bbRootOptVal_eq_optVal (net : ChargingNetwork N T)
    (hzl : net.IsDiscreteZeroLaxity)
    (hfull : net.optVal * net.deltaT = -∑ i : Fin N, net.energyDemand i) :
    net.bbNodeOptVal (fun _ ↦ none) = net.optVal := by
  obtain ⟨⟨X_star, A_star⟩, hopt⟩ := net.optimalPairs_nonempty
  exact (net.bbNodeOptVal_eq_optVal_of_agrees hzl hfull hopt (fun _ _ h ↦ by simp at h)).2

/-- **Repaired Theorem 5.2, Part 3 (Ternary Search Tree Attainment)**:
Taking the minimum of `net.bbNodeOptVal` across all `3^N` ternary-tree leaves `φ : Fin N → Fin 3`
attains `net.optVal` (`p₁*`). -/
theorem iInf_bbLeafOptVal_eq_optVal (net : ChargingNetwork N T)
    (hzl : net.IsDiscreteZeroLaxity)
    (hfull : net.optVal * net.deltaT = -∑ i : Fin N, net.energyDemand i) :
    (⨅ φ : Fin N → Fin 3, net.bbNodeOptVal (fun i ↦ some (φ i))) = net.optVal := by
  obtain ⟨⟨X_star, A_star⟩, hopt⟩ := net.optimalPairs_nonempty
  let φ_star : Fin N → Fin 3 := phaseSelectionEquiv N ⟨X_star, hopt.1.1⟩
  have hagrees_star : ∀ i p_idx, (some (φ_star i) : Option (Fin 3)) = some p_idx →
      X_star p_idx i = 1 := by
    intro i p_idx hassign
    injection hassign with hp
    subst hp
    exact apply_phaseSelectionEquiv N ⟨X_star, hopt.1.1⟩ i
  have hleaf_star : net.bbNodeOptVal (fun i ↦ some (φ_star i)) = net.optVal :=
    (net.bbNodeOptVal_eq_optVal_of_agrees hzl hfull hopt hagrees_star).2
  apply le_antisymm
  · refine (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) φ_star).trans_eq hleaf_star
  · refine le_ciInf fun φ ↦ ?_
    let X_φ : Matrix (Fin 3) (Fin N) ℝ := ((phaseSelectionEquiv N).symm φ).1
    have hX_φ : X_φ ∈ phaseSelectionSet N := ((phaseSelectionEquiv N).symm φ).2
    have h0_mem : (X_φ, (0 : Matrix (Fin 3) (Fin T) ℝ)) ∈
        net.bbNodeFeasiblePairs (fun i ↦ some (φ i)) := by
      refine (net.mem_bbNodeFeasiblePairs_leaf_iff φ (X_φ, 0)).mpr ⟨rfl, hX_φ,
        net.zero_mem_pxaNetworkConstraint, fun m j ↦ ?_⟩
      rw [Matrix.zero_mul, Matrix.zero_apply, Matrix.mul_apply]
      exact Finset.sum_nonneg fun i _ ↦
        mul_nonneg ((mem_phaseSelectionSet_iff X_φ).mp hX_φ |>.nonneg m i)
          (mul_nonneg net.rMax_nonneg (net.presenceMatrix_nonneg i j))
    rw [bbNodeOptVal_def]
    refine le_csInf ⟨aggPhaseObj 0, 0, ⟨(X_φ, 0), h0_mem, rfl⟩, rfl⟩ ?_
    rintro y ⟨P, ⟨q, hq, rfl⟩, rfl⟩
    exact net.bbNode_aggPhaseObj_ge_optVal hzl hfull hq

end ChargingNetwork

/-! ### Standing-assumption-compliant counterexamples for `README.md#formalization-notes` -/

private lemma phiStack_mul_map_apply_local {T : ℕ} (nRatio : ℝ) (M : Matrix (Fin 3) (Fin T) ℝ)
    (k : Fin 6) (j : Fin T) :
    ((phiStack nRatio) * (M.map Complex.ofReal)) k j =
      if hk : k.1 < 3 then (phi1 *ᵥ (Complex.ofReal ∘ fun m ↦ M m j)) ⟨k.1, hk⟩
      else (phi2 nRatio *ᵥ (Complex.ofReal ∘ fun m ↦ M m j)) ⟨k.1 - 3, by omega⟩ := by
  by_cases hk : k.1 < 3
  · simp only [hk, ↓reduceDIte, Matrix.mul_apply, Matrix.map_apply, Matrix.mulVec_apply_eq_sum,
      Function.comp_apply, phiStack_apply_lt hk]
  · simp only [hk, ↓reduceDIte, Matrix.mul_apply, Matrix.map_apply, Matrix.mulVec_apply_eq_sum,
      Function.comp_apply, phiStack_apply_ge hk]

/-- Unweighted inverse allocation from Eq. (17) (`\eqref{eqn:A_c}`) of the paper, dividing
`P_{m,j}` by the total phase count `n_m = ∑ i, X_{m,i}` regardless of EV presence `E_{i,j}`. -/
noncomputable def paperEq17Alloc {N T : ℕ} (X : Matrix (Fin 3) (Fin N) ℝ)
    (P : Matrix (Fin 3) (Fin T) ℝ) : Matrix (Fin N) (Fin T) ℝ :=
  Matrix.of fun i j ↦
    ∑ m : Fin 3, if X m i = 1 then P m j / (∑ i' : Fin N, X m i') else 0

lemma paperEq17Alloc_def {N T : ℕ} (X : Matrix (Fin 3) (Fin N) ℝ)
    (P : Matrix (Fin 3) (Fin T) ℝ) :
    paperEq17Alloc X P = Matrix.of fun i j ↦
      ∑ m : Fin 3, if X m i = 1 then P m j / (∑ i' : Fin N, X m i') else 0 := rfl

@[simp, grind =] lemma paperEq17Alloc_apply {N T : ℕ} (X : Matrix (Fin 3) (Fin N) ℝ)
    (P : Matrix (Fin 3) (Fin T) ℝ) (i : Fin N) (j : Fin T) :
    paperEq17Alloc X P i j =
      ∑ m : Fin 3, if X m i = 1 then P m j / (∑ i' : Fin N, X m i') else 0 := rfl

/-- Demand matrix for `errataNetEq17`. -/
noncomputable def errataDemandEq17 : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i k ↦
    match i.1, k.1 with
    | 0, 0 => 1 | 0, 1 => 1 / 2 | 0, _ => 1
    | _, 0 => 2 | _, 1 => 1 / 2 | _, _ => 1

lemma errataDemandEq17_nonneg (i : Fin 2) (k : Fin 3) : 0 ≤ errataDemandEq17 i k := by
  fin_cases i <;> fin_cases k <;> simp [errataDemandEq17]

/-- Concrete `ChargingNetwork 2 2` satisfying `IsDiscreteZeroLaxity` and `IsPaperZeroLaxity`,
used to falsify Eq. (17) (`paperEq17Alloc`). -/
noncomputable def errataNetEq17 : ChargingNetwork 2 2 where
  demandMatrix := errataDemandEq17
  demandMatrix_nonneg := errataDemandEq17_nonneg
  rMax := 1
  rMax_nonneg := by norm_num
  deltaT := 1
  deltaT_pos := by norm_num
  nRatio := 1
  nRatio_ne_zero := by norm_num
  c1 := 10
  c1_nonneg := by norm_num
  c2 := 10
  c2_nonneg := by norm_num

/-- **Counterexample to Eq. (17) (`\eqref{eqn:A_c}`)**: on `errataNetEq17` (which satisfies both
`IsPaperZeroLaxity` and `IsDiscreteZeroLaxity`), assigning both EVs to phase `0` and taking
`P = [[1, 1], [0, 0], [0, 0]]` gives `(X, P) ∈ errataNetEq17.pxaRelaxationP1`, yet
`paperEq17Alloc X P ∉ errataNetEq17.chargerConstraint` because `paperEq17Alloc X P 1 0 = 1 / 2 > 0`
while EV `1` is not present at time step `0` (`E_{1,0} = 0`). -/
theorem paperEq17Alloc_not_mem_chargerConstraint :
    let X : Matrix (Fin 3) (Fin 2) ℝ := ((phaseSelectionEquiv 2).symm (fun _ ↦ 0)).1
    let P : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun m _ ↦ if m = 0 then 1 else 0
    errataNetEq17.IsDiscreteZeroLaxity ∧
    (X, P) ∈ errataNetEq17.pxaRelaxationP1 ∧
    paperEq17Alloc X P ∉ errataNetEq17.chargerConstraint := by
  intro X P
  have hzl : errataNetEq17.IsDiscreteZeroLaxity := by
    intro i
    rw [Fin.sum_univ_two]
    fin_cases i <;>
      (simp only [ChargingNetwork.presenceMatrix_apply, errataNetEq17, errataDemandEq17,
        Matrix.of_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one];
       norm_num)
  have hX : X ∈ phaseSelectionSet 2 := ((phaseSelectionEquiv 2).symm (fun _ ↦ 0)).2
  have hP_soc : P ∈ errataNetEq17.pxaNetworkConstraint := by
    refine ⟨fun m j ↦ by dsimp [P]; split_ifs <;> norm_num, fun k j ↦ ?_⟩
    have hv : (fun m : Fin 3 ↦ P m j) = fun m : Fin 3 ↦ if m = 0 then (1 : ℝ) else 0 := by
      ext m; simp [P]
    rw [phiStack_mul_map_apply_local, hv]
    by_cases hk : k.1 < 3
    · simp only [hk, ↓reduceDIte, ChargingNetwork.cMaxMatrix_apply, ↓reduceIte]
      rw [← sq_le_sq₀ (norm_nonneg _) errataNetEq17.c1_nonneg]
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk' with rfl | rfl | rfl
      · change ‖(phi1 *ᵥ (Complex.ofReal ∘ fun m : Fin 3 ↦ if m = 0 then (1 : ℝ) else 0)) 0‖ ^ 2 ≤
            errataNetEq17.c1 ^ 2
        rw [norm_sq_phi1_mulVec_zero]; simp [errataNetEq17]
      · change ‖(phi1 *ᵥ (Complex.ofReal ∘ fun m : Fin 3 ↦ if m = 0 then (1 : ℝ) else 0)) 1‖ ^ 2 ≤
            errataNetEq17.c1 ^ 2
        rw [norm_sq_phi1_mulVec_one]; simp [errataNetEq17]
      · change ‖(phi1 *ᵥ (Complex.ofReal ∘ fun m : Fin 3 ↦ if m = 0 then (1 : ℝ) else 0)) 2‖ ^ 2 ≤
            errataNetEq17.c1 ^ 2
        rw [norm_sq_phi1_mulVec_two]; simp [errataNetEq17]
    · simp only [hk, ↓reduceDIte, ChargingNetwork.cMaxMatrix_apply, ↓reduceIte]
      rw [← sq_le_sq₀ (norm_nonneg _) errataNetEq17.c2_nonneg]
      have hk' : k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases hk' with rfl | rfl | rfl
      · change ‖(phi2 errataNetEq17.nRatio *ᵥ
            (Complex.ofReal ∘ fun m : Fin 3 ↦ if m = 0 then (1 : ℝ) else 0)) 0‖ ^ 2 ≤
            errataNetEq17.c2 ^ 2
        rw [norm_sq_phi2_mulVec_zero]; simp [errataNetEq17]
      · change ‖(phi2 errataNetEq17.nRatio *ᵥ
            (Complex.ofReal ∘ fun m : Fin 3 ↦ if m = 0 then (1 : ℝ) else 0)) 1‖ ^ 2 ≤
            errataNetEq17.c2 ^ 2
        rw [norm_sq_phi2_mulVec_one]; simp [errataNetEq17]; norm_num
      · change ‖(phi2 errataNetEq17.nRatio *ᵥ
            (Complex.ofReal ∘ fun m : Fin 3 ↦ if m = 0 then (1 : ℝ) else 0)) 2‖ ^ 2 ≤
            errataNetEq17.c2 ^ 2
        rw [norm_sq_phi2_mulVec_two]; simp [errataNetEq17]
  have hPM : ∀ m j, (P * (1 : Matrix (Fin 2) (Fin 2) ℝ)) m j ≤
      (X * (errataNetEq17.rMax • errataNetEq17.presenceMatrix)) m j := by
    intro m j
    rw [Matrix.mul_one, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases m <;> fin_cases j <;>
      simp only [P, X, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        phaseSelectionEquiv_symm_apply, ChargingNetwork.presenceMatrix_apply,
        errataNetEq17, errataDemandEq17, Fin.val_zero, Fin.val_one] <;>
      norm_num
  have hnot_cr : paperEq17Alloc X P ∉ errataNetEq17.chargerConstraint := by
    intro hcr
    have h10 := (hcr 1 0).2
    have hE10 : errataNetEq17.presenceMatrix 1 0 = 0 := by
      simp only [ChargingNetwork.presenceMatrix_apply, errataNetEq17, errataDemandEq17,
        Matrix.of_apply, Fin.val_one, Fin.val_zero]
      norm_num
    have hA10 : paperEq17Alloc X P 1 0 = 1 / 2 := by
      simp only [paperEq17Alloc_apply, X, P, Matrix.of_apply, phaseSelectionEquiv_symm_apply,
        Fin.sum_univ_three, Fin.sum_univ_two]
      norm_num
    rw [hA10, hE10, mul_zero] at h10
    linarith
  exact ⟨hzl, ⟨hX, hP_soc, hPM⟩, hnot_cr⟩

/-- Demand matrix for `counterexampleNet51` (`N = 4, T = 1`): EVs `0, 1, 2` have `(a_i, d_i, e_i) =
`(1, 1/3, 1/3)` and EV `3` has `(1, 0, 0)`, so `E_{i,0} = 1` for all `i ∈ {0, 1, 2, 3}`. -/
noncomputable def counterexampleDemand51 : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun i k ↦
    match i.1, k.1 with
    | 0, 0 => 1 | 0, 1 => 1 / 3 | 0, _ => 1 / 3
    | 1, 0 => 1 | 1, 1 => 1 / 3 | 1, _ => 1 / 3
    | 2, 0 => 1 | 2, 1 => 1 / 3 | 2, _ => 1 / 3
    | _, 0 => 1 | _, 1 => 0     | _, _ => 0

lemma counterexampleDemand51_nonneg (i : Fin 4) (k : Fin 3) :
    0 ≤ counterexampleDemand51 i k := by
  fin_cases i <;> fin_cases k <;> simp [counterexampleDemand51]

/-- Concrete `ChargingNetwork 4 1` satisfying `IsPaperZeroLaxity` (`Δ_T r_max d_i = e_i`), used to
falsify Theorem 5.1 under the paper's literal hypothesis. -/
noncomputable def counterexampleNet51 : ChargingNetwork 4 1 where
  demandMatrix := counterexampleDemand51
  demandMatrix_nonneg := counterexampleDemand51_nonneg
  rMax := 1
  rMax_nonneg := by norm_num
  deltaT := 1
  deltaT_pos := by norm_num
  nRatio := 1
  nRatio_ne_zero := by norm_num
  c1 := 1
  c1_nonneg := by norm_num
  c2 := 1
  c2_nonneg := by norm_num

/-- `counterexampleNet51` satisfies the paper's literal zero-laxity condition
`IsPaperZeroLaxity`. -/
theorem counterexampleNet51_isPaperZeroLaxity : counterexampleNet51.IsPaperZeroLaxity := by
  intro i
  fin_cases i <;> simp [counterexampleNet51, counterexampleDemand51]

private lemma two_active_sum_bound {v : Fin 3 → ℝ} (hv0 : 0 ≤ v 0) (hv1 : 0 ≤ v 1) (hv2 : 0 ≤ v 2)
    (hzero : v 0 = 0 ∨ v 1 = 0 ∨ v 2 = 0)
    (hrow0 : v 0 ^ 2 + v 1 ^ 2 + 4 * v 2 ^ 2 - v 0 * v 1 + 2 * v 1 * v 2 + 2 * v 2 * v 0 ≤ 1)
    (hrow1 : 4 * v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + 2 * v 0 * v 1 - v 1 * v 2 + 2 * v 2 * v 0 ≤ 1)
    (hrow2 : v 0 ^ 2 + 4 * v 1 ^ 2 + v 2 ^ 2 + 2 * v 0 * v 1 + 2 * v 1 * v 2 - v 2 * v 0 ≤ 1) :
    (v 0 + v 1 + v 2) ^ 2 ≤ 4 / 7 := by
  rcases hzero with h0 | h1 | h2
  · rw [h0] at hrow1 hrow2 ⊢
    nlinarith [sq_nonneg (v 1 - v 2)]
  · rw [h1] at hrow0 hrow2 ⊢
    nlinarith [sq_nonneg (v 0 - v 2)]
  · rw [h2] at hrow0 hrow1 ⊢
    nlinarith [sq_nonneg (v 0 - v 1)]

private lemma three_phase_sum_le_one {P : Matrix (Fin 3) (Fin 1) ℝ}
    (hP : P ∈ counterexampleNet51.pxaNetworkConstraint) :
    P 0 0 + P 1 0 + P 2 0 ≤ 1 := by
  have hsq_rows : ∀ r : Fin 3,
      ‖(phi2 counterexampleNet51.nRatio *ᵥ
        (Complex.ofReal ∘ fun m : Fin 3 ↦ P m 0)) r‖ ^ 2 ≤ 1 := by
    intro r
    have hsoc := hP.2 ⟨r.1 + 3, by omega⟩ 0
    rw [phiStack_mul_map_apply_local] at hsoc
    have hr3 : ¬ (⟨r.1 + 3, by omega⟩ : Fin 6).1 < 3 := by dsimp; omega
    simp only [hr3, ↓reduceDIte, ChargingNetwork.cMaxMatrix_apply] at hsoc
    have hsub : (⟨(r.1 + 3) - 3, by omega⟩ : Fin 3) = r := by ext; simp
    rw [hsub] at hsoc
    have hsq := (sq_le_sq₀ (norm_nonneg _) counterexampleNet51.c2_nonneg).mpr hsoc
    simpa [counterexampleNet51] using hsq
  have hr0 := hsq_rows 0
  have hr1 := hsq_rows 1
  have hr2 := hsq_rows 2
  rw [norm_sq_phi2_mulVec_zero] at hr0
  rw [norm_sq_phi2_mulVec_one] at hr1
  rw [norm_sq_phi2_mulVec_two] at hr2
  simp only [counterexampleNet51, one_pow, div_one] at hr0 hr1 hr2
  nlinarith [sq_nonneg (P 0 0 - P 1 0), sq_nonneg (P 1 0 - P 2 0), sq_nonneg (P 2 0 - P 0 0),
    hP.1 0 0, hP.1 1 0, hP.1 2 0]

private noncomputable def counterexampleXBad51 : Matrix (Fin 3) (Fin 4) ℝ :=
  ((phaseSelectionEquiv 4).symm
    (fun i ↦ match i.1 with | 0 => 0 | 1 => 0 | 2 => 1 | _ => 2)).1

private lemma counterexampleNet51_pxaOptimal :
    counterexampleXBad51 ∈ counterexampleNet51.pxaOptimalPhaseMatrices
      (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (counterexampleNet51.rMax • counterexampleNet51.presenceMatrix) := by
  have hX_bad : counterexampleXBad51 ∈ phaseSelectionSet 4 :=
    ((phaseSelectionEquiv 4).symm
      (fun i ↦ match i.1 with | 0 => 0 | 1 => 0 | 2 => 1 | _ => 2)).2
  let P_star : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / 3
  have hc1 : counterexampleNet51.c1 = 1 := rfl
  have hc2 : counterexampleNet51.c2 = 1 := rfl
  have hnr : counterexampleNet51.nRatio = 1 := rfl
  have hP_star_soc : P_star ∈ counterexampleNet51.pxaNetworkConstraint := by
    refine ⟨fun _ _ ↦ by dsimp [P_star]; norm_num, fun k j ↦ ?_⟩
    have hv : (fun m : Fin 3 ↦ P_star m j) = fun _ : Fin 3 ↦ (1 / 3 : ℝ) := by
      ext m; simp [P_star]
    rw [phiStack_mul_map_apply_local, hv]
    by_cases hk : k.1 < 3
    · simp only [hk, ↓reduceDIte, ChargingNetwork.cMaxMatrix_apply, ↓reduceIte, hc1]
      rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one]
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk' with rfl | rfl | rfl
      · change ‖(phi1 *ᵥ _) 0‖ ^ 2 ≤ 1 ^ 2
        rw [norm_sq_phi1_mulVec_zero]; norm_num
      · change ‖(phi1 *ᵥ _) 1‖ ^ 2 ≤ 1 ^ 2
        rw [norm_sq_phi1_mulVec_one]; norm_num
      · change ‖(phi1 *ᵥ _) 2‖ ^ 2 ≤ 1 ^ 2
        rw [norm_sq_phi1_mulVec_two]; norm_num
    · simp only [hk, ↓reduceDIte, ChargingNetwork.cMaxMatrix_apply, ↓reduceIte, hc2, hnr]
      rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one]
      have hk' : k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases hk' with rfl | rfl | rfl
      · change ‖(phi2 1 *ᵥ _) 0‖ ^ 2 ≤ 1 ^ 2
        rw [norm_sq_phi2_mulVec_zero]; norm_num
      · change ‖(phi2 1 *ᵥ _) 1‖ ^ 2 ≤ 1 ^ 2
        rw [norm_sq_phi2_mulVec_one]; norm_num
      · change ‖(phi2 1 *ᵥ _) 2‖ ^ 2 ≤ 1 ^ 2
        rw [norm_sq_phi2_mulVec_two]; norm_num
  have hP_star_PM : ∀ m j, (P_star * (1 : Matrix (Fin 1) (Fin 1) ℝ)) m j ≤
      (counterexampleXBad51 *
        (counterexampleNet51.rMax • counterexampleNet51.presenceMatrix)) m j := by
    intro m j
    rw [Matrix.mul_one, Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases m <;> fin_cases j <;>
      (simp only [P_star, counterexampleXBad51, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        phaseSelectionEquiv_symm_apply, ChargingNetwork.presenceMatrix_apply,
        counterexampleNet51, counterexampleDemand51];
       norm_num)
  have hP_star_opt : (counterexampleXBad51, P_star) ∈ counterexampleNet51.pxaOptimalPairs
      (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (counterexampleNet51.rMax • counterexampleNet51.presenceMatrix) := by
    refine ⟨⟨hX_bad, hP_star_soc, hP_star_PM⟩, fun q hq ↦ ?_⟩
    change aggPhaseObj P_star ≤ aggPhaseObj q.2
    rw [aggPhaseObj_apply, aggPhaseObj_apply, neg_le_neg_iff]
    simp only [Fin.sum_univ_three, Fin.sum_univ_one]
    have hP_val : P_star 0 0 + P_star 1 0 + P_star 2 0 = 1 := by
      simp [P_star]; norm_num
    rw [hP_val]
    exact three_phase_sum_le_one hq.2.1
  exact (counterexampleNet51.mem_pxaOptimalPhaseMatrices_iff _ _ _).mpr ⟨P_star, hP_star_opt⟩

private lemma counterexampleXBad51_not_optimal :
    counterexampleXBad51 ∉ counterexampleNet51.optimalPhaseMatrices := by
  rintro ⟨p_bad, hopt_bad, hp_fst⟩
  let A_bad : Matrix (Fin 4) (Fin 1) ℝ := p_bad.2
  let X_good : Matrix (Fin 3) (Fin 4) ℝ :=
    ((phaseSelectionEquiv 4).symm
      (fun i ↦ match i.1 with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 0)).1
  have hX_good : X_good ∈ phaseSelectionSet 4 :=
    ((phaseSelectionEquiv 4).symm
      (fun i ↦ match i.1 with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 0)).2
  let A_good : Matrix (Fin 4) (Fin 1) ℝ :=
    Matrix.of fun i _ ↦ if i.1 < 3 then 1 / 3 else 0
  have hA_good_cr : A_good ∈ counterexampleNet51.chargerConstraint := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      (simp only [A_good, ChargingNetwork.presenceMatrix_apply, counterexampleNet51,
        counterexampleDemand51, Matrix.of_apply];
       norm_num)
  have hA_good_cd : A_good ∈ counterexampleNet51.demandConstraint := by
    refine ⟨fun i j ↦ (hA_good_cr i j).1, fun i ↦ ?_⟩
    fin_cases i <;>
      simp [A_good, counterexampleNet51, counterexampleDemand51]
  have hA_good_soc : (X_good, A_good) ∈ counterexampleNet51.networkConstraint := by
    refine ⟨⟨hX_good, fun i j ↦ (hA_good_cr i j).1⟩, fun k j ↦ ?_⟩
    have hv : (fun m : Fin 3 ↦ (X_good * A_good) m j) = fun _ : Fin 3 ↦ (1 / 3 : ℝ) := by
      ext m; fin_cases m <;> fin_cases j <;>
        simp [X_good, A_good, Matrix.mul_apply, Fin.sum_univ_four]
    rw [phiStack_mul_map_apply_local, hv]
    have hc1 : counterexampleNet51.c1 = 1 := rfl
    have hc2 : counterexampleNet51.c2 = 1 := rfl
    have hnr : counterexampleNet51.nRatio = 1 := rfl
    by_cases hk : k.1 < 3
    · simp only [hk, ↓reduceDIte, ChargingNetwork.cMaxMatrix_apply, ↓reduceIte, hc1]
      rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one]
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk' with rfl | rfl | rfl
      · change ‖(phi1 *ᵥ _) 0‖ ^ 2 ≤ 1 ^ 2
        rw [norm_sq_phi1_mulVec_zero]; norm_num
      · change ‖(phi1 *ᵥ _) 1‖ ^ 2 ≤ 1 ^ 2
        rw [norm_sq_phi1_mulVec_one]; norm_num
      · change ‖(phi1 *ᵥ _) 2‖ ^ 2 ≤ 1 ^ 2
        rw [norm_sq_phi1_mulVec_two]; norm_num
    · simp only [hk, ↓reduceDIte, ChargingNetwork.cMaxMatrix_apply, ↓reduceIte, hc2, hnr]
      rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one]
      have hk' : k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases hk' with rfl | rfl | rfl
      · change ‖(phi2 1 *ᵥ _) 0‖ ^ 2 ≤ 1 ^ 2
        rw [norm_sq_phi2_mulVec_zero]; norm_num
      · change ‖(phi2 1 *ᵥ _) 1‖ ^ 2 ≤ 1 ^ 2
        rw [norm_sq_phi2_mulVec_one]; norm_num
      · change ‖(phi2 1 *ᵥ _) 2‖ ^ 2 ≤ 1 ^ 2
        rw [norm_sq_phi2_mulVec_two]; norm_num
  have hle_good : chargingObj A_bad ≤ chargingObj A_good :=
    hopt_bad.2 ⟨hX_good, ⟨hA_good_cr, hA_good_cd⟩, hA_good_soc⟩
  have hgood_val : chargingObj A_good = -1 := by
    rw [chargingObj_apply, Fin.sum_univ_four, Fin.sum_univ_one]
    simp [A_good]
    norm_num
  rcases hopt_bad.1 with ⟨_, ⟨hcr_b, hcd_b⟩, hsoc_b⟩
  have hsoc_b' : (counterexampleXBad51, A_bad) ∈ counterexampleNet51.networkConstraint := by
    simpa [hp_fst, A_bad] using hsoc_b
  have hA30 : A_bad 3 0 = 0 := by
    have hd3 := hcd_b.2 3
    simp only [Fin.sum_univ_one, counterexampleNet51, counterexampleDemand51,
      Matrix.of_apply, mul_one] at hd3
    exact le_antisymm hd3 (hcd_b.1 3 0)
  have hsq_rows : ∀ r : Fin 3,
      ‖(phi2 counterexampleNet51.nRatio *ᵥ
        (Complex.ofReal ∘ fun m : Fin 3 ↦ (counterexampleXBad51 * A_bad) m 0)) r‖ ^ 2 ≤ 1 := by
    intro r
    have hsoc := hsoc_b'.2 ⟨r.1 + 3, by omega⟩ 0
    rw [phiStack_mul_map_apply_local] at hsoc
    have hr3 : ¬ (⟨r.1 + 3, by omega⟩ : Fin 6).1 < 3 := by dsimp; omega
    simp only [hr3, ↓reduceDIte, ChargingNetwork.cMaxMatrix_apply] at hsoc
    have hsub : (⟨(r.1 + 3) - 3, by omega⟩ : Fin 3) = r := by ext; simp
    rw [hsub] at hsoc
    have hsq := (sq_le_sq₀ (norm_nonneg _) counterexampleNet51.c2_nonneg).mpr hsoc
    simpa [counterexampleNet51] using hsq
  have hr0 := hsq_rows 0
  have hr1 := hsq_rows 1
  have hr2 := hsq_rows 2
  rw [norm_sq_phi2_mulVec_zero] at hr0
  rw [norm_sq_phi2_mulVec_one] at hr1
  rw [norm_sq_phi2_mulVec_two] at hr2
  simp only [counterexampleNet51, one_pow, div_one] at hr0 hr1 hr2
  have hv0 : (counterexampleXBad51 * A_bad) 0 0 = A_bad 0 0 + A_bad 1 0 := by
    simp [counterexampleXBad51, A_bad, Matrix.mul_apply, Fin.sum_univ_four]
  have hv1 : (counterexampleXBad51 * A_bad) 1 0 = A_bad 2 0 := by
    simp [counterexampleXBad51, A_bad, Matrix.mul_apply, Fin.sum_univ_four]
  have hv2 : (counterexampleXBad51 * A_bad) 2 0 = 0 := by
    simp [counterexampleXBad51, A_bad, Matrix.mul_apply, Fin.sum_univ_four, hA30]
  have hsum_sq := two_active_sum_bound
    (v := fun m ↦ (counterexampleXBad51 * A_bad) m 0)
    (by rw [hv0]; linarith [hcd_b.1 0 0, hcd_b.1 1 0])
    (by rw [hv1]; exact hcd_b.1 2 0)
    (by rw [hv2])
    (Or.inr (Or.inr hv2))
    hr0 hr1 hr2
  rw [hv0, hv1, hv2] at hsum_sq
  rw [hgood_val, chargingObj_apply] at hle_good
  simp only [Fin.sum_univ_four, Fin.sum_univ_one] at hle_good
  have hsum_nonneg : 0 ≤ A_bad 0 0 + A_bad 1 0 + A_bad 2 0 := by
    linarith [hcd_b.1 0 0, hcd_b.1 1 0, hcd_b.1 2 0]
  nlinarith

/-- **Counterexample to Theorem 5.1**: on `counterexampleNet51`,
`IsPaperZeroLaxity` holds, and the phase assignment `X_bad` putting EVs `0, 1` on phase `0`,
EV `2` on phase `1`, and EV `3` on phase `2` is globally optimal for `(P2)` with
`(M, W) = (I_1, r_max E)`, yet `X_bad ∉ counterexampleNet51.optimalPhaseMatrices` because
`X_bad` achieves at best `-√(4 / 7) > -1` in `(P1)` while `X_good` achieves `-1`. -/
theorem counterexampleThm51_not_optimal :
    let X_bad : Matrix (Fin 3) (Fin 4) ℝ :=
      ((phaseSelectionEquiv 4).symm
        (fun i ↦ match i.1 with | 0 => 0 | 1 => 0 | 2 => 1 | _ => 2)).1
    counterexampleNet51.IsPaperZeroLaxity ∧
    X_bad ∈ counterexampleNet51.pxaOptimalPhaseMatrices
      (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (counterexampleNet51.rMax • counterexampleNet51.presenceMatrix) ∧
    X_bad ∉ counterexampleNet51.optimalPhaseMatrices :=
  ⟨counterexampleNet51_isPaperZeroLaxity,
   counterexampleNet51_pxaOptimal,
   counterexampleXBad51_not_optimal⟩

/-- Demand matrix for `counterexampleNet52`. -/
noncomputable def counterexampleDemand52 : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of fun _ _ ↦ 1

lemma counterexampleDemand52_nonneg (i : Fin 1) (k : Fin 3) :
    0 ≤ counterexampleDemand52 i k := by
  simp [counterexampleDemand52]

/-- Concrete `ChargingNetwork 1 2` satisfying both `IsPaperZeroLaxity` and
`p₁* Δ_T = -∑_i e_i`, used to falsify Theorem 5.2. -/
noncomputable def counterexampleNet52 : ChargingNetwork 1 2 where
  demandMatrix := counterexampleDemand52
  demandMatrix_nonneg := counterexampleDemand52_nonneg
  rMax := 1
  rMax_nonneg := by norm_num
  deltaT := 1
  deltaT_pos := by norm_num
  nRatio := 1
  nRatio_ne_zero := by norm_num
  c1 := 10
  c1_nonneg := by norm_num
  c2 := 10
  c2_nonneg := by norm_num

/-- **Counterexample to Theorem 5.2**: on `counterexampleNet52`, both
`IsPaperZeroLaxity` (`Δ_T r_max d_0 = 1 = e_0`) and `optVal * deltaT = -∑_i e_i` hold, yet
`pxaOptVal 1 (r_max • E) = -2 ≠ -1 = optVal`. -/
theorem counterexampleThm52_pxaOptVal_ne_optVal :
    counterexampleNet52.IsPaperZeroLaxity ∧
    counterexampleNet52.optVal * counterexampleNet52.deltaT =
      -∑ i : Fin 1, counterexampleNet52.energyDemand i ∧
    counterexampleNet52.pxaOptVal (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (counterexampleNet52.rMax • counterexampleNet52.presenceMatrix) ≠
      counterexampleNet52.optVal := by
  have hp : counterexampleNet52.IsPaperZeroLaxity := by
    intro i; fin_cases i; simp [counterexampleNet52, counterexampleDemand52]
  let X0 : Matrix (Fin 3) (Fin 1) ℝ := ((phaseSelectionEquiv 1).symm (fun _ ↦ 0)).1
  have hX0 : X0 ∈ phaseSelectionSet 1 := ((phaseSelectionEquiv 1).symm (fun _ ↦ 0)).2
  let A1 : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  have hA1_cr : A1 ∈ counterexampleNet52.chargerConstraint := by
    intro i j
    fin_cases i; fin_cases j <;>
      simp [A1, ChargingNetwork.presenceMatrix_apply, counterexampleNet52, counterexampleDemand52]
  have hA1_cd : A1 ∈ counterexampleNet52.demandConstraint := by
    refine ⟨fun i j ↦ (hA1_cr i j).1, fun i ↦ ?_⟩
    fin_cases i
    simp [A1, counterexampleNet52, counterexampleDemand52]
  have hA1_soc : (X0, A1) ∈ counterexampleNet52.networkConstraint := by
    refine ⟨⟨hX0, fun i j ↦ (hA1_cr i j).1⟩, fun k j ↦ ?_⟩
    have hv : (fun m : Fin 3 ↦ (X0 * A1) m j) =
        fun m : Fin 3 ↦ if m = 0 ∧ j = 0 then (1 : ℝ) else 0 := by
      ext m; fin_cases m <;> fin_cases j <;> simp [X0, A1, Matrix.mul_apply]
    rw [phiStack_mul_map_apply_local, hv]
    by_cases hk : k.1 < 3
    · simp only [hk, ↓reduceDIte, ChargingNetwork.cMaxMatrix_apply, ↓reduceIte]
      rw [← sq_le_sq₀ (norm_nonneg _) counterexampleNet52.c1_nonneg]
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk' with rfl | rfl | rfl
      · change ‖(phi1 *ᵥ _) 0‖ ^ 2 ≤ counterexampleNet52.c1 ^ 2
        rw [norm_sq_phi1_mulVec_zero]; fin_cases j <;> simp [counterexampleNet52]
      · change ‖(phi1 *ᵥ _) 1‖ ^ 2 ≤ counterexampleNet52.c1 ^ 2
        rw [norm_sq_phi1_mulVec_one]; fin_cases j <;> simp [counterexampleNet52]
      · change ‖(phi1 *ᵥ _) 2‖ ^ 2 ≤ counterexampleNet52.c1 ^ 2
        rw [norm_sq_phi1_mulVec_two]; fin_cases j <;> simp [counterexampleNet52]
    · simp only [hk, ↓reduceDIte, ChargingNetwork.cMaxMatrix_apply, ↓reduceIte]
      rw [← sq_le_sq₀ (norm_nonneg _) counterexampleNet52.c2_nonneg]
      have hk' : k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases hk' with rfl | rfl | rfl
      · change ‖(phi2 counterexampleNet52.nRatio *ᵥ _) 0‖ ^ 2 ≤ counterexampleNet52.c2 ^ 2
        rw [norm_sq_phi2_mulVec_zero]; fin_cases j <;> simp [counterexampleNet52]
      · change ‖(phi2 counterexampleNet52.nRatio *ᵥ _) 1‖ ^ 2 ≤ counterexampleNet52.c2 ^ 2
        rw [norm_sq_phi2_mulVec_one]
        fin_cases j
        · simp [counterexampleNet52]; norm_num
        · simp [counterexampleNet52]
      · change ‖(phi2 counterexampleNet52.nRatio *ᵥ _) 2‖ ^ 2 ≤ counterexampleNet52.c2 ^ 2
        rw [norm_sq_phi2_mulVec_two]; fin_cases j <;> simp [counterexampleNet52]
  have hopt1 : counterexampleNet52.optVal = -1 := by
    obtain ⟨p_star, hp_star⟩ := counterexampleNet52.optimalPairs_nonempty
    rw [counterexampleNet52.optVal_eq_chargingObj_of_mem_optimalPairs hp_star]
    apply le_antisymm
    · have hle := hp_star.2 ⟨hX0, ⟨hA1_cr, hA1_cd⟩, hA1_soc⟩
      change chargingObj p_star.2 ≤ chargingObj A1 at hle
      have hval1 : chargingObj A1 = -1 := by
        rw [chargingObj_apply, Fin.sum_univ_one, Fin.sum_univ_two]
        simp [A1]
      linarith
    · have hd0 := hp_star.1.2.1.2.2 0
      simp only [Fin.sum_univ_two, counterexampleNet52, counterexampleDemand52,
        Matrix.of_apply, mul_one] at hd0
      rw [chargingObj_apply, Fin.sum_univ_one, Fin.sum_univ_two]
      linarith
  have hfull : counterexampleNet52.optVal * counterexampleNet52.deltaT =
      -∑ i : Fin 1, counterexampleNet52.energyDemand i := by
    rw [hopt1]
    simp [counterexampleNet52, counterexampleDemand52]
  let P2 : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun m _ ↦ if m = 0 then 1 else 0
  have hP2_soc : P2 ∈ counterexampleNet52.pxaNetworkConstraint := by
    refine ⟨fun m j ↦ by dsimp [P2]; split_ifs <;> norm_num, fun k j ↦ ?_⟩
    have hv : (fun m : Fin 3 ↦ P2 m j) = fun m : Fin 3 ↦ if m = 0 then (1 : ℝ) else 0 := by
      ext m; simp [P2]
    rw [phiStack_mul_map_apply_local, hv]
    by_cases hk : k.1 < 3
    · simp only [hk, ↓reduceDIte, ChargingNetwork.cMaxMatrix_apply, ↓reduceIte]
      rw [← sq_le_sq₀ (norm_nonneg _) counterexampleNet52.c1_nonneg]
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk' with rfl | rfl | rfl
      · change ‖(phi1 *ᵥ _) 0‖ ^ 2 ≤ counterexampleNet52.c1 ^ 2
        rw [norm_sq_phi1_mulVec_zero]; fin_cases j <;> simp [counterexampleNet52]
      · change ‖(phi1 *ᵥ _) 1‖ ^ 2 ≤ counterexampleNet52.c1 ^ 2
        rw [norm_sq_phi1_mulVec_one]; fin_cases j <;> simp [counterexampleNet52]
      · change ‖(phi1 *ᵥ _) 2‖ ^ 2 ≤ counterexampleNet52.c1 ^ 2
        rw [norm_sq_phi1_mulVec_two]; fin_cases j <;> simp [counterexampleNet52]
    · simp only [hk, ↓reduceDIte, ChargingNetwork.cMaxMatrix_apply, ↓reduceIte]
      rw [← sq_le_sq₀ (norm_nonneg _) counterexampleNet52.c2_nonneg]
      have hk' : k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases hk' with rfl | rfl | rfl
      · change ‖(phi2 counterexampleNet52.nRatio *ᵥ _) 0‖ ^ 2 ≤ counterexampleNet52.c2 ^ 2
        rw [norm_sq_phi2_mulVec_zero]; fin_cases j <;> simp [counterexampleNet52]
      · change ‖(phi2 counterexampleNet52.nRatio *ᵥ _) 1‖ ^ 2 ≤ counterexampleNet52.c2 ^ 2
        rw [norm_sq_phi2_mulVec_one]; fin_cases j <;> (simp [counterexampleNet52]; norm_num)
      · change ‖(phi2 counterexampleNet52.nRatio *ᵥ _) 2‖ ^ 2 ≤ counterexampleNet52.c2 ^ 2
        rw [norm_sq_phi2_mulVec_two]; fin_cases j <;> simp [counterexampleNet52]
  have hP2_PM : ∀ m j, (P2 * (1 : Matrix (Fin 2) (Fin 2) ℝ)) m j ≤
      (X0 * (counterexampleNet52.rMax • counterexampleNet52.presenceMatrix)) m j := by
    intro m j
    rw [Matrix.mul_one]
    fin_cases m <;> fin_cases j <;>
      simp [P2, X0, Matrix.mul_apply, ChargingNetwork.presenceMatrix_apply,
        counterexampleNet52, counterexampleDemand52]
  have hpxa_le : counterexampleNet52.pxaOptVal (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (counterexampleNet52.rMax • counterexampleNet52.presenceMatrix) ≤ -2 := by
    have hle := counterexampleNet52.pxaOptVal_le_aggPhaseObj_of_mem
      (p := (X0, P2)) ⟨hX0, hP2_soc, hP2_PM⟩
    have hP2_val : aggPhaseObj P2 = -2 := by
      simp only [aggPhaseObj_apply, P2, Matrix.of_apply, Fin.sum_univ_three, Fin.sum_univ_two]
      norm_num
    linarith
  exact ⟨hp, hfull, by linarith⟩

end Papers.arxiv_2205_10499
