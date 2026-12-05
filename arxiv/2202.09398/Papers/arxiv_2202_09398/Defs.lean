module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Fereydounian, Aryan Mokhtari,
   Ramtin Pedarsani, Hamed Hassani, "Provably Private Distributed Averaging Consensus: An
   Information-Theoretic Approach", arXiv:2202.09398, https://arxiv.org/abs/2202.09398, DOI:
   https://doi.org/10.1109/tit.2023.3300711. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Density
public import Mathlib.Probability.Moments.Variance

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Probability.Independence.Process.Basic

/-!
# PPAC Distributed Consensus Protocol and Privacy Leakage Definitions

This module formalizes the core definitions and structural properties of the Provably Private
Averaging Consensus (PPAC) protocol, its probabilistic independence and moment model, and its
mutual-information privacy leakage measures under standard Lean axioms.

## Main declarations

* `IsNeighborChoice`, `exists_isNeighborChoice_of_connected`, `PPACNoiseIdx`, `PPACSourceIdx`,
  `card_ppacNoiseIdx`, `card_ppacSourceIdx`: neighbor-choice maps $m_i \in N_i$, pure-noise index
  set $S$ ($|S| = 2|E| - |V|$), and $2|E|$-element randomness source index set.
* `ppacFragmentMatrix`, `ppacInit`, `ppacState`, `sum_ppacFragmentMatrix_neighborFinset`,
  `sum_ppacInit`, `ppacState_succ_apply`, `sum_ppacState`: preparation matrix $\Gamma$, initial
  state $\mathbf{v}(0) = \Gamma^\top \mathbf{1}_n$, trajectory $\mathbf{v}(t) = W^t \mathbf{v}(0)$,
  local neighbor update, and sum preservation.
* `ppacSourceVec`, `ppacSourceRV`, `IsPPACRandomness`, `IsPPACRandomness.indepFun_u_compl`,
  `ppacSourceMean`, `ppacSourceVar`, `ppacMeanMax`, `ppacVarMax`: independent continuous randomness
  sources with Lebesgue PDFs, means, variances, $\mu_{\max}$, and $\sigma_{\max}^2$.
* `PPACDeltaRowIdx`, `PPACLambdaRowIdx`, `PPACPrepRowIdx`, `PPACObsRowIdx`, `PPACObsInfRowIdx`,
  `ppacPrepVec`, `ppacObsVec`, `ppacObsInfVec`, `ppacObsRV`, `ppacObsInfRV`, `ppacPrivacyLeakage`,
  `ppacPrivacyLeakageInf`: observed data $\mathfrak{D}_i(t)$, $\mathfrak{D}_i(\infty)$ and privacy
  leakage $\pi_i^{(j)}(t)$, $\pi_i^{(j)}(\infty)$.

## Source correspondence

* , , `\eqref{split}`, `\eqref{update}` in
  `arxiv.tex`: `ppacFragmentMatrix`,
  `sum_ppacFragmentMatrix_neighborFinset`, `ppacInit`, `ppacState`, `ppacState_succ_apply`,
  `sum_ppacInit`, `sum_ppacState`.
* `\eqref{index-set}`, ,  in
  `arxiv.tex`: `IsNeighborChoice`,
  `exists_isNeighborChoice_of_connected`, `PPACNoiseIdx`, `PPACSourceIdx`, `card_ppacNoiseIdx`,
  `card_ppacSourceIdx`, `IsPPACRandomness`, `IsPPACRandomness.indepFun_u_compl`,
  `ppacSourceMean`, `ppacPrivateMean`, `ppacNoiseMean`, `ppacSourceVar`, `ppacPrivateVar`,
  `ppacNoiseVar`, `ppacMeanMax`, `ppacVarMax`.
* `\eqref{eq11}`, , `\eqref{a2}` in
  `arxiv.tex` and `appendix.tex`:
  `PPACDeltaRowIdx`, `PPACLambdaRowIdx`, `PPACPrepRowIdx`, `PPACObsRowIdx`, `PPACObsInfRowIdx`,
  `ppacPrepVec`, `ppacObsVec`, `ppacObsInfVec`, `ppacObsRV`, `ppacObsInfRV`,
  `ppacPrivacyLeakage`, `ppacPrivacyLeakageInf`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_09398

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Matrix

variable {V : Type*}

section NeighborChoice

/-- A neighbor choice for a simple graph $G$ is a function $m : V \to V$ selecting an adjacent
vertex $m_i \in N_i$ for every node $i \in V$. -/
def IsNeighborChoice (G : SimpleGraph V) (m : V → V) : Prop := ∀ i, G.Adj i (m i)

/-- Logical characterization of `IsNeighborChoice`. -/
theorem isNeighborChoice_def (G : SimpleGraph V) (m : V → V) :
    IsNeighborChoice G m ↔ ∀ i, G.Adj i (m i) := by rfl

@[simp, grind =] theorem isNeighborChoice_iff (G : SimpleGraph V) (m : V → V) :
    IsNeighborChoice G m ↔ ∀ i, G.Adj i (m i) := by rfl

/-- Every vertex $i$ is adjacent to its chosen neighbor $m_i$. -/
theorem IsNeighborChoice.adj {G : SimpleGraph V} {m : V → V} (hm : IsNeighborChoice G m)
    (i : V) : G.Adj i (m i) := hm i

/-- Every chosen neighbor $m_i$ is distinct from $i$. -/
theorem IsNeighborChoice.ne {G : SimpleGraph V} {m : V → V} (hm : IsNeighborChoice G m)
    (i : V) : m i ≠ i := (hm i).ne.symm

/-- Every connected simple graph on a nontrivial vertex type admits a neighbor choice $m$. -/
theorem exists_isNeighborChoice_of_connected {G : SimpleGraph V} [Nontrivial V]
    (hG : G.Connected) : ∃ m : V → V, IsNeighborChoice G m := by
  have hadj : ∀ i : V, ∃ j : V, G.Adj i j := fun i ↦ by
    have hi : i ∈ G.support := by rw [hG.preconnected.support_eq_univ]; trivial
    exact (G.mem_support).mp hi
  exact ⟨fun i ↦ Classical.choose (hadj i), fun i ↦ Classical.choose_spec (hadj i)⟩

/-- The pure-noise index set $S = \{(i, j) : j \in N_i \setminus \{m_i\}\}$ of directed adjacent
pairs whose preparation-phase fragment is pure independent noise. -/
abbrev PPACNoiseIdx (G : SimpleGraph V) (m : V → V) : Type _ :=
  { p : V × V // G.Adj p.1 p.2 ∧ p.2 ≠ m p.1 }

/-- The concatenated randomness source index set indexing the private values $\{u_i\}_{i \in V}$
followed by the pure-noise messages $\{\Gamma_{ij}\}_{(i, j) \in S}$. -/
abbrev PPACSourceIdx (G : SimpleGraph V) (m : V → V) : Type _ := V ⊕ PPACNoiseIdx G m

/-- Equivalence between `PPACNoiseIdx G m` and the sigma type grouping pure-noise neighbors by
sender vertex $i \in V$. -/
def ppacNoiseIdxSigmaEquiv (G : SimpleGraph V) (m : V → V) :
    PPACNoiseIdx G m ≃ Σ i : V, { j : V // G.Adj i j ∧ j ≠ m i } where
  toFun p := ⟨p.1.1, ⟨p.1.2, p.2.1, p.2.2⟩⟩
  invFun q := ⟨(q.1, q.2.1), q.2.2.1, q.2.2.2⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl

@[simp, grind =] theorem ppacNoiseIdxSigmaEquiv_apply (G : SimpleGraph V) (m : V → V)
    (p : PPACNoiseIdx G m) :
    ppacNoiseIdxSigmaEquiv G m p = ⟨p.1.1, ⟨p.1.2, p.2.1, p.2.2⟩⟩ := by rfl

@[simp, grind =] theorem ppacNoiseIdxSigmaEquiv_symm_apply (G : SimpleGraph V) (m : V → V)
    (q : Σ i : V, { j : V // G.Adj i j ∧ j ≠ m i }) :
    (ppacNoiseIdxSigmaEquiv G m).symm q = ⟨(q.1, q.2.1), q.2.2.1, q.2.2.2⟩ := by rfl

private def ppacSourceIdxSigmaEquiv [DecidableEq V] (G : SimpleGraph V) {m : V → V}
    (hm : IsNeighborChoice G m) : PPACSourceIdx G m ≃ Σ i : V, { j : V // G.Adj i j } where
  toFun | Sum.inl i => ⟨i, ⟨m i, hm i⟩⟩ | Sum.inr p => ⟨p.1.1, ⟨p.1.2, p.2.1⟩⟩
  invFun q := if h : q.2.1 = m q.1 then Sum.inl q.1 else Sum.inr ⟨(q.1, q.2.1), q.2.2, h⟩
  left_inv := fun | Sum.inl _ => by simp | Sum.inr ⟨⟨_, _⟩, _, hne⟩ => by simp [hne]
  right_inv := fun ⟨i, ⟨j, _⟩⟩ ↦ by by_cases h : j = m i <;> simp [h]

section Cardinality

/-- Every graph admitting a neighbor choice satisfies $|V| \le 2|E|$. -/
theorem card_le_two_mul_card_edgeFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : V → V} (hm : IsNeighborChoice G m) : Fintype.card V ≤ 2 * G.edgeFinset.card := by
  have hle : ∑ _i : V, 1 ≤ ∑ i : V, G.degree i :=
    Finset.sum_le_sum fun i _ ↦ (hm i).degree_pos_left
  simpa [G.sum_degrees_eq_twice_card_edges] using hle

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Under a neighbor choice $m$, the total number of concatenated randomness sources is $2|E|$. -/
theorem card_ppacSourceIdx {m : V → V} (hm : IsNeighborChoice G m) :
    Fintype.card (PPACSourceIdx G m) = 2 * G.edgeFinset.card := by
  rw [Fintype.card_congr (ppacSourceIdxSigmaEquiv G hm), Fintype.card_sigma]
  have hdeg : ∀ i : V, Fintype.card { j : V // G.Adj i j } = G.degree i := fun i ↦ by
    rw [← G.card_neighborFinset_eq_degree, Fintype.card_of_subtype (G.neighborFinset i)
      (fun j ↦ G.mem_neighborFinset i j)]
  simp_rw [hdeg, G.sum_degrees_eq_twice_card_edges]

/-- The pure-noise index cardinality plus $|V|$ equals $2|E|$ under a neighbor choice. -/
theorem card_ppacNoiseIdx_add_card {m : V → V} (hm : IsNeighborChoice G m) :
    Fintype.card (PPACNoiseIdx G m) + Fintype.card V = 2 * G.edgeFinset.card := by
  rw [add_comm, ← Fintype.card_sum]
  exact card_ppacSourceIdx G hm

/-- Under a neighbor choice, the cardinality of the pure-noise index set $S$ is $2|E| - |V|$. -/
theorem card_ppacNoiseIdx {m : V → V} (hm : IsNeighborChoice G m) :
    Fintype.card (PPACNoiseIdx G m) = 2 * G.edgeFinset.card - Fintype.card V := by
  have h := card_ppacNoiseIdx_add_card G hm
  omega

end Cardinality

end NeighborChoice

section ProtocolDynamics

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (m : V → V)

/-- The PPAC preparation fragment matrix $\Gamma \in \mathbb{R}^{V \times V}$, whose $(i, j)$
entry is $\Gamma_{ij} = \eta_{ij}$ for $j \in N_i \setminus \{m_i\}$,
$\Gamma_{i, m_i} = u_i - \sum_{q \in N_i \setminus \{m_i\}} \eta_{iq}$ when $m_i \in N_i$,
and $0$ when $i$ and $j$ are not adjacent. -/
noncomputable def ppacFragmentMatrix (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if h : G.Adj i j then
      if hj : j = m i then
        u i - ∑ q : { q : V // G.Adj i q ∧ q ≠ m i }, η ⟨(i, q.1), q.2.1, q.2.2⟩
      else η ⟨(i, j), h, hj⟩
    else 0

/-- Explicit matrix formula for `ppacFragmentMatrix`. -/
theorem ppacFragmentMatrix_def (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ) :
    ppacFragmentMatrix G m u η = Matrix.of fun i j ↦
      if h : G.Adj i j then
        if hj : j = m i then
          u i - ∑ q : { q : V // G.Adj i q ∧ q ≠ m i }, η ⟨(i, q.1), q.2.1, q.2.2⟩
        else η ⟨(i, j), h, hj⟩
      else 0 := by rfl

@[simp, grind =] theorem ppacFragmentMatrix_apply_of_not_adj {u : V → ℝ}
    {η : PPACNoiseIdx G m → ℝ} {i j : V} (h : ¬ G.Adj i j) :
    ppacFragmentMatrix G m u η i j = 0 := by simp [ppacFragmentMatrix, h]

@[simp, grind =] theorem ppacFragmentMatrix_apply_of_adj_ne {u : V → ℝ}
    {η : PPACNoiseIdx G m → ℝ} {i j : V} (h : G.Adj i j) (hj : j ≠ m i) :
    ppacFragmentMatrix G m u η i j = η ⟨(i, j), h, hj⟩ := by simp [ppacFragmentMatrix, h, hj]

/-- Evaluation of `ppacFragmentMatrix` at the chosen neighbor $j = m_i$. -/
theorem ppacFragmentMatrix_apply_of_eq_choice {u : V → ℝ} {η : PPACNoiseIdx G m → ℝ}
    {i j : V} (h : G.Adj i j) (hj : j = m i) :
    ppacFragmentMatrix G m u η i j =
      u i - ∑ q : { q : V // G.Adj i q ∧ q ≠ m i }, η ⟨(i, q.1), q.2.1, q.2.2⟩ := by
  subst hj; simp [ppacFragmentMatrix, h]

@[simp, grind =] theorem ppacFragmentMatrix_apply_choice {u : V → ℝ}
    {η : PPACNoiseIdx G m → ℝ} {i : V} (h : G.Adj i (m i)) :
    ppacFragmentMatrix G m u η i (m i) =
      u i - ∑ q : { q : V // G.Adj i q ∧ q ≠ m i }, η ⟨(i, q.1), q.2.1, q.2.2⟩ := by
  simp [ppacFragmentMatrix, h]

/-- Each node's outgoing preparation fragments sum over its neighborhood $N_i$ to $u_i$. -/
theorem sum_ppacFragmentMatrix_neighborFinset {m : V → V} (hm : IsNeighborChoice G m)
    (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ) (i : V) :
    ∑ j ∈ G.neighborFinset i, ppacFragmentMatrix G m u η i j = u i := by
  have hmem : m i ∈ G.neighborFinset i := (G.mem_neighborFinset i (m i)).mpr (hm i)
  rw [← Finset.add_sum_erase _ _ hmem, ppacFragmentMatrix_apply_choice G m (hm i)]
  have hsub : ∑ j ∈ (G.neighborFinset i).erase (m i), ppacFragmentMatrix G m u η i j =
      ∑ q : { q : V // G.Adj i q ∧ q ≠ m i }, η ⟨(i, q.1), q.2.1, q.2.2⟩ :=
    Finset.sum_bij (fun j hj ↦ ⟨j, (G.mem_neighborFinset i j).mp
      (Finset.mem_of_mem_erase hj), Finset.ne_of_mem_erase hj⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun q _ ↦ ⟨q.1, Finset.mem_erase.mpr ⟨q.2.2, (G.mem_neighborFinset i q.1).mpr q.2.1⟩, rfl⟩)
      fun j hj ↦ ppacFragmentMatrix_apply_of_adj_ne G m
        ((G.mem_neighborFinset i j).mp (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)
  rw [hsub, sub_add_cancel]

/-- Each row of the PPAC fragment matrix $\Gamma$ sums over all vertices $V$ to $u_i$. -/
theorem sum_ppacFragmentMatrix_univ {m : V → V} (hm : IsNeighborChoice G m)
    (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ) (i : V) :
    ∑ j : V, ppacFragmentMatrix G m u η i j = u i := by
  rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset i))]
  · exact sum_ppacFragmentMatrix_neighborFinset G hm u η i
  · intro j _ hj
    exact ppacFragmentMatrix_apply_of_not_adj G m (mt (G.mem_neighborFinset i j).mpr hj)

/-- The PPAC consensus initialization $v_i(0) = \sum_{k \in N_i} \Gamma_{ki}$. -/
noncomputable def ppacInit (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ) : V → ℝ :=
  fun i ↦ ∑ k ∈ G.neighborFinset i, ppacFragmentMatrix G m u η k i

/-- Explicit function formula for `ppacInit`. -/
theorem ppacInit_def (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ) :
    ppacInit G m u η = fun i ↦ ∑ k ∈ G.neighborFinset i, ppacFragmentMatrix G m u η k i := by rfl

@[simp, grind =] theorem ppacInit_apply (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ) (i : V) :
    ppacInit G m u η i = ∑ k ∈ G.neighborFinset i, ppacFragmentMatrix G m u η k i := by rfl

/-- Because $\Gamma_{ki} = 0$ when $k$ and $i$ are not adjacent, $v_i(0)$ equals the column sum
$\sum_{k \in V} \Gamma_{ki}$ over all vertices. -/
theorem ppacInit_apply_eq_sum_univ (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ) (i : V) :
    ppacInit G m u η i = ∑ k : V, ppacFragmentMatrix G m u η k i := by
  rw [ppacInit_apply]
  refine Finset.sum_subset (Finset.subset_univ (G.neighborFinset i)) fun k _ hk ↦ ?_
  exact ppacFragmentMatrix_apply_of_not_adj G m fun h ↦ hk ((G.mem_neighborFinset i k).mpr h.symm)

/-- The PPAC initialization vector satisfies $\mathbf{v}(0) = \Gamma^\top \mathbf{1}_n$. -/
theorem ppacInit_eq_transpose_mulVec_one (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ) :
    ppacInit G m u η = (ppacFragmentMatrix G m u η)ᵀ *ᵥ fun _ ↦ (1 : ℝ) := by
  ext i; rw [ppacInit_apply_eq_sum_univ, Matrix.mulVec_apply_eq_sum]; simp [Matrix.transpose_apply]

/-- The preparation phase preserves the global sum: $\sum_{i \in V} v_i(0) = \sum_{i \in V} u_i$. -/
theorem sum_ppacInit {m : V → V} (hm : IsNeighborChoice G m) (u : V → ℝ)
    (η : PPACNoiseIdx G m → ℝ) : ∑ i : V, ppacInit G m u η i = ∑ i : V, u i := by
  simp_rw [ppacInit_apply_eq_sum_univ]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ sum_ppacFragmentMatrix_univ G hm u η k

/-- The PPAC consensus state $\mathbf{v}(t) = W^t \mathbf{v}(0)$ at iteration $t \in \mathbb{N}$. -/
noncomputable def ppacState (W : Matrix V V ℝ) (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ)
    (t : ℕ) : V → ℝ := (W ^ t) *ᵥ ppacInit G m u η

/-- Explicit matrix-vector formula for `ppacState`. -/
theorem ppacState_def (W : Matrix V V ℝ) (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ) (t : ℕ) :
    ppacState G m W u η t = (W ^ t) *ᵥ ppacInit G m u η := by rfl

@[simp, grind =] theorem ppacState_zero (W : Matrix V V ℝ) (u : V → ℝ)
    (η : PPACNoiseIdx G m → ℝ) : ppacState G m W u η 0 = ppacInit G m u η := by simp [ppacState]

/-- One step of the PPAC consensus trajectory satisfies $\mathbf{v}(t + 1) = W \mathbf{v}(t)$. -/
theorem ppacState_succ_eq_mulVec (W : Matrix V V ℝ) (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ)
    (t : ℕ) : ppacState G m W u η (t + 1) = W *ᵥ ppacState G m W u η t := by
  rw [ppacState_def, ppacState_def, pow_succ', Matrix.mulVec_mulVec]

/-- When $W$ has off-diagonal sparsity matching $G$, the PPAC state evolves via the local neighbor
update $v_i(t + 1) = W_{ii} v_i(t) + \sum_{j \in N_i} W_{ij} v_j(t)$. -/
theorem ppacState_succ_apply {m : V → V} {W : Matrix V V ℝ} {u : V → ℝ}
    {η : PPACNoiseIdx G m → ℝ} {t : ℕ} {i : V}
    (hW : ∀ j, j ≠ i → ¬ G.Adj i j → W i j = 0) :
    ppacState G m W u η (t + 1) i =
      W i i * ppacState G m W u η t i +
        ∑ j ∈ G.neighborFinset i, W i j * ppacState G m W u η t j := by
  rw [ppacState_succ_eq_mulVec, Matrix.mulVec_apply_eq_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1; symm
  refine Finset.sum_subset (fun j hj ↦ Finset.mem_erase.mpr
    ⟨((G.mem_neighborFinset i j).mp hj).ne.symm, Finset.mem_univ j⟩) fun j hj hjn ↦ ?_
  rw [hW j (Finset.ne_of_mem_erase hj) (fun h ↦ hjn ((G.mem_neighborFinset i j).mpr h)), zero_mul]

/-- If $W$ is column-stochastic ($W^\top \mathbf{1}_n = \mathbf{1}_n$) and $m$ is a neighbor choice,
then PPAC preserves the sum $\sum_{i \in V} v_i(t) = \sum_{i \in V} u_i$ for all $t$. -/
theorem sum_ppacState {m : V → V} (hm : IsNeighborChoice G m) {W : Matrix V V ℝ}
    (hWt : (Wᵀ *ᵥ fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ)) (u : V → ℝ)
    (η : PPACNoiseIdx G m → ℝ) (t : ℕ) :
    ∑ i : V, ppacState G m W u η t i = ∑ i : V, u i := by
  induction t with
  | zero => rw [ppacState_zero, sum_ppacInit G hm u η]
  | succ t ih =>
    simp_rw [ppacState_succ_eq_mulVec, Matrix.mulVec_apply_eq_sum]
    rw [Finset.sum_comm]
    have hcol : ∀ j : V, ∑ i : V, W i j * ppacState G m W u η t j =
        ppacState G m W u η t j := fun j ↦ by
      have hj : ∑ i : V, W i j = 1 := by
        simpa [Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply] using congr_fun hWt j
      rw [← Finset.sum_mul, hj, one_mul]
    simp_rw [hcol]; exact ih

end ProtocolDynamics

section ProbabilisticModel

variable {Ω : Type*}

/-- Deterministic concatenation $\mathbf{g} = \{u_i\}_{i \in V} \times
\{\Gamma_{ij}\}_{(i,j) \in S}$ of private values and pure-noise fragments. -/
def ppacSourceVec (G : SimpleGraph V) (m : V → V) (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ) :
    PPACSourceIdx G m → ℝ := Sum.elim u η

/-- Explicit `Sum.elim` formula for `ppacSourceVec`. -/
theorem ppacSourceVec_def (G : SimpleGraph V) (m : V → V) (u : V → ℝ)
    (η : PPACNoiseIdx G m → ℝ) : ppacSourceVec G m u η = Sum.elim u η := by rfl
@[simp, grind =] theorem ppacSourceVec_inl (G : SimpleGraph V) (m : V → V) (u : V → ℝ)
    (η : PPACNoiseIdx G m → ℝ) (i : V) : ppacSourceVec G m u η (Sum.inl i) = u i := by rfl
@[simp, grind =] theorem ppacSourceVec_inr (G : SimpleGraph V) (m : V → V) (u : V → ℝ)
    (η : PPACNoiseIdx G m → ℝ) (p : PPACNoiseIdx G m) :
    ppacSourceVec G m u η (Sum.inr p) = η p := by rfl

/-- Random-variable vector $\mathbf{g}(\omega)$ concatenating the private values and pure-noise
fragments on a sample space $\Omega$. -/
def ppacSourceRV (G : SimpleGraph V) (m : V → V) (u : Ω → V → ℝ)
    (η : Ω → PPACNoiseIdx G m → ℝ) (ω : Ω) : PPACSourceIdx G m → ℝ :=
  ppacSourceVec G m (u ω) (η ω)

/-- Explicit formula for `ppacSourceRV` at sample point $\omega$. -/
theorem ppacSourceRV_def (G : SimpleGraph V) (m : V → V) (u : Ω → V → ℝ)
    (η : Ω → PPACNoiseIdx G m → ℝ) (ω : Ω) :
    ppacSourceRV G m u η ω = ppacSourceVec G m (u ω) (η ω) := by rfl
@[simp, grind =] theorem ppacSourceRV_apply (G : SimpleGraph V) (m : V → V) (u : Ω → V → ℝ)
    (η : Ω → PPACNoiseIdx G m → ℝ) (ω : Ω) (s : PPACSourceIdx G m) :
    ppacSourceRV G m u η ω s = ppacSourceVec G m (u ω) (η ω) s := by rfl

/-- Standing probabilistic independence and continuity condition for PPAC: all randomness sources
(the private values $\{u_i\}_{i \in V}$ and the pure noises $\{\Gamma_{ij}\}_{(i,j) \in S}$) are
mutually independent continuous random variables admitting Lebesgue probability density functions
under $P$. -/
def IsPPACRandomness [MeasurableSpace Ω] (G : SimpleGraph V) (m : V → V)
    (u : Ω → V → ℝ) (η : Ω → PPACNoiseIdx G m → ℝ) (P : Measure Ω) : Prop :=
  ProbabilityTheory.iIndepFun (fun s : PPACSourceIdx G m ↦ fun ω ↦ ppacSourceRV G m u η ω s) P ∧
    ∀ s : PPACSourceIdx G m, MeasureTheory.HasPDF (fun ω ↦ ppacSourceRV G m u η ω s) P

/-- Logical characterization of `IsPPACRandomness`. -/
theorem isPPACRandomness_def [MeasurableSpace Ω] (G : SimpleGraph V) (m : V → V)
    (u : Ω → V → ℝ) (η : Ω → PPACNoiseIdx G m → ℝ) (P : Measure Ω) :
    IsPPACRandomness G m u η P ↔
      ProbabilityTheory.iIndepFun
          (fun s : PPACSourceIdx G m ↦ fun ω ↦ ppacSourceRV G m u η ω s) P ∧
        ∀ s : PPACSourceIdx G m,
          MeasureTheory.HasPDF (fun ω ↦ ppacSourceRV G m u η ω s) P := by rfl

@[simp, grind =] theorem isPPACRandomness_iff [MeasurableSpace Ω] (G : SimpleGraph V) (m : V → V)
    (u : Ω → V → ℝ) (η : Ω → PPACNoiseIdx G m → ℝ) (P : Measure Ω) :
    IsPPACRandomness G m u η P ↔
      ProbabilityTheory.iIndepFun
          (fun s : PPACSourceIdx G m ↦ fun ω ↦ ppacSourceRV G m u η ω s) P ∧
        ∀ s : PPACSourceIdx G m,
          MeasureTheory.HasPDF (fun ω ↦ ppacSourceRV G m u η ω s) P := by rfl

section RandomnessAPI

variable [MeasurableSpace Ω] {G : SimpleGraph V} {m : V → V} {u : Ω → V → ℝ}
  {η : Ω → PPACNoiseIdx G m → ℝ} {P : Measure Ω}

/-- Mutual independence of the concatenated randomness sources from `IsPPACRandomness`. -/
theorem IsPPACRandomness.iIndepFun (h : IsPPACRandomness G m u η P) :
    ProbabilityTheory.iIndepFun
      (fun s : PPACSourceIdx G m ↦ fun ω ↦ ppacSourceRV G m u η ω s) P := h.1

/-- Existence of a Lebesgue PDF for each randomness source from `IsPPACRandomness`. -/
theorem IsPPACRandomness.hasPDF (h : IsPPACRandomness G m u η P) (s : PPACSourceIdx G m) :
    MeasureTheory.HasPDF (fun ω ↦ ppacSourceRV G m u η ω s) P := h.2 s

/-- A measure satisfying `IsPPACRandomness` is a probability measure. -/
theorem IsPPACRandomness.isProbabilityMeasure (h : IsPPACRandomness G m u η P) :
    IsProbabilityMeasure P := h.iIndepFun.isProbabilityMeasure

/-- Each randomness source coordinate is a.e.-measurable under $P$. -/
theorem IsPPACRandomness.aemeasurable_source (h : IsPPACRandomness G m u η P)
    (s : PPACSourceIdx G m) : AEMeasurable (fun ω ↦ ppacSourceRV G m u η ω s) P := by
  have _ := h.hasPDF s; exact HasPDF.aemeasurable _ P volume

/-- Each private value $u_i$ is a.e.-measurable under $P$. -/
theorem IsPPACRandomness.aemeasurable_u (h : IsPPACRandomness G m u η P) (i : V) :
    AEMeasurable (fun ω ↦ u ω i) P := by simpa using h.aemeasurable_source (Sum.inl i)

/-- Each pure-noise fragment $\eta_p$ is a.e.-measurable under $P$. -/
theorem IsPPACRandomness.aemeasurable_noise (h : IsPPACRandomness G m u η P)
    (p : PPACNoiseIdx G m) : AEMeasurable (fun ω ↦ η ω p) P := by
  simpa using h.aemeasurable_source (Sum.inr p)

/-- When the vertex type is countable (in particular finite), the concatenated randomness-source
process `ppacSourceRV` is a.e.-measurable under $P$. -/
theorem IsPPACRandomness.aemeasurable_sourceRV [Countable V]
    (h : IsPPACRandomness G m u η P) : AEMeasurable (ppacSourceRV G m u η) P :=
  aemeasurable_pi_iff.mpr fun s ↦ h.aemeasurable_source s

/-- Each private value $u_j$ is independent of the family of all remaining $2|E| - 1$ randomness
sources indexed by $\{s : \mathrm{PPACSourceIdx} \mid s \ne \mathrm{inl}\,j\}$. -/
theorem IsPPACRandomness.indepFun_u_compl (h : IsPPACRandomness G m u η P) (j : V) :
    (fun ω ↦ u ω j) ⟂ᵢ[P]
      (fun ω (s : { s : PPACSourceIdx G m // s ≠ Sum.inl j }) ↦ ppacSourceRV G m u η ω s.1) := by
  have hdisj : Disjoint ({Sum.inl j} : Set (PPACSourceIdx G m)) { s | s ≠ Sum.inl j } := by simp
  have hind := h.iIndepFun.indepFun_set₀ hdisj (fun s ↦ h.aemeasurable_source s)
  exact hind.comp (measurable_pi_apply ⟨Sum.inl j, Set.mem_singleton _⟩) measurable_id

end RandomnessAPI

section Moments

variable [MeasurableSpace Ω]

/-- Mean of a PPAC randomness source $s \in \mathrm{PPACSourceIdx}$. -/
noncomputable def ppacSourceMean (G : SimpleGraph V) (m : V → V) (u : Ω → V → ℝ)
    (η : Ω → PPACNoiseIdx G m → ℝ) (P : Measure Ω) (s : PPACSourceIdx G m) : ℝ :=
  ∫ ω, ppacSourceRV G m u η ω s ∂P

/-- Mean $\mu_i$ of node $i$'s private value $u_i$. -/
noncomputable def ppacPrivateMean (u : Ω → V → ℝ) (P : Measure Ω) (i : V) : ℝ := ∫ ω, u ω i ∂P

/-- Mean $\mu_{k\ell}$ of a pure-noise fragment $\Gamma_{k\ell}$ for $(k,\ell) \in S$. -/
noncomputable def ppacNoiseMean (G : SimpleGraph V) (m : V → V)
    (η : Ω → PPACNoiseIdx G m → ℝ) (P : Measure Ω) (p : PPACNoiseIdx G m) : ℝ := ∫ ω, η ω p ∂P

/-- Variance of a PPAC randomness source $s \in \mathrm{PPACSourceIdx}$. -/
noncomputable def ppacSourceVar (G : SimpleGraph V) (m : V → V) (u : Ω → V → ℝ)
    (η : Ω → PPACNoiseIdx G m → ℝ) (P : Measure Ω) (s : PPACSourceIdx G m) : ℝ :=
  ProbabilityTheory.variance (fun ω ↦ ppacSourceRV G m u η ω s) P

/-- Variance $\sigma_i^2$ of node $i$'s private value $u_i$. -/
noncomputable def ppacPrivateVar (u : Ω → V → ℝ) (P : Measure Ω) (i : V) : ℝ :=
  ProbabilityTheory.variance (fun ω ↦ u ω i) P

/-- Variance $\sigma_{k\ell}^2$ of a pure-noise fragment $\Gamma_{k\ell}$ for $(k,\ell) \in S$. -/
noncomputable def ppacNoiseVar (G : SimpleGraph V) (m : V → V)
    (η : Ω → PPACNoiseIdx G m → ℝ) (P : Measure Ω) (p : PPACNoiseIdx G m) : ℝ :=
  ProbabilityTheory.variance (fun ω ↦ η ω p) P

/-- Explicit integral formula for `ppacSourceMean`. -/
theorem ppacSourceMean_def (G : SimpleGraph V) (m : V → V) (u : Ω → V → ℝ)
    (η : Ω → PPACNoiseIdx G m → ℝ) (P : Measure Ω) (s : PPACSourceIdx G m) :
    ppacSourceMean G m u η P s = ∫ ω, ppacSourceRV G m u η ω s ∂P := by rfl
/-- Explicit integral formula for `ppacPrivateMean`. -/
theorem ppacPrivateMean_def (u : Ω → V → ℝ) (P : Measure Ω) (i : V) :
    ppacPrivateMean u P i = ∫ ω, u ω i ∂P := by rfl
/-- Explicit integral formula for `ppacNoiseMean`. -/
theorem ppacNoiseMean_def (G : SimpleGraph V) (m : V → V)
    (η : Ω → PPACNoiseIdx G m → ℝ) (P : Measure Ω) (p : PPACNoiseIdx G m) :
    ppacNoiseMean G m η P p = ∫ ω, η ω p ∂P := by rfl
/-- Explicit variance formula for `ppacSourceVar`. -/
theorem ppacSourceVar_def (G : SimpleGraph V) (m : V → V) (u : Ω → V → ℝ)
    (η : Ω → PPACNoiseIdx G m → ℝ) (P : Measure Ω) (s : PPACSourceIdx G m) :
    ppacSourceVar G m u η P s =
      ProbabilityTheory.variance (fun ω ↦ ppacSourceRV G m u η ω s) P := by rfl
/-- Explicit variance formula for `ppacPrivateVar`. -/
theorem ppacPrivateVar_def (u : Ω → V → ℝ) (P : Measure Ω) (i : V) :
    ppacPrivateVar u P i = ProbabilityTheory.variance (fun ω ↦ u ω i) P := by rfl
/-- Explicit variance formula for `ppacNoiseVar`. -/
theorem ppacNoiseVar_def (G : SimpleGraph V) (m : V → V)
    (η : Ω → PPACNoiseIdx G m → ℝ) (P : Measure Ω) (p : PPACNoiseIdx G m) :
    ppacNoiseVar G m η P p = ProbabilityTheory.variance (fun ω ↦ η ω p) P := by rfl

@[simp, grind =] theorem ppacSourceMean_inl (G : SimpleGraph V) (m : V → V) (u : Ω → V → ℝ)
    (η : Ω → PPACNoiseIdx G m → ℝ) (P : Measure Ω) (i : V) :
    ppacSourceMean G m u η P (Sum.inl i) = ppacPrivateMean u P i := by rfl
@[simp, grind =] theorem ppacSourceMean_inr (G : SimpleGraph V) (m : V → V) (u : Ω → V → ℝ)
    (η : Ω → PPACNoiseIdx G m → ℝ) (P : Measure Ω) (p : PPACNoiseIdx G m) :
    ppacSourceMean G m u η P (Sum.inr p) = ppacNoiseMean G m η P p := by rfl
@[simp, grind =] theorem ppacSourceVar_inl (G : SimpleGraph V) (m : V → V) (u : Ω → V → ℝ)
    (η : Ω → PPACNoiseIdx G m → ℝ) (P : Measure Ω) (i : V) :
    ppacSourceVar G m u η P (Sum.inl i) = ppacPrivateVar u P i := by rfl
@[simp, grind =] theorem ppacSourceVar_inr (G : SimpleGraph V) (m : V → V) (u : Ω → V → ℝ)
    (η : Ω → PPACNoiseIdx G m → ℝ) (P : Measure Ω) (p : PPACNoiseIdx G m) :
    ppacSourceVar G m u η P (Sum.inr p) = ppacNoiseVar G m η P p := by rfl

section MomentBounds

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (m : V → V)
  (u : Ω → V → ℝ) (η : Ω → PPACNoiseIdx G m → ℝ) (P : Measure Ω)

/-- Maximum absolute mean $\mu_{\max}$ across all $2|E|$ PPAC randomness sources. -/
noncomputable def ppacMeanMax : ℝ :=
  (((Finset.univ : Finset (PPACSourceIdx G m)).sup fun s ↦
    ‖ppacSourceMean G m u η P s‖₊ : ℝ≥0) : ℝ)

/-- Maximum variance $\sigma_{\max}^2$ across all $2|E|$ PPAC randomness sources. -/
noncomputable def ppacVarMax : ℝ :=
  (((Finset.univ : Finset (PPACSourceIdx G m)).sup fun s ↦
    Real.toNNReal (ppacSourceVar G m u η P s) : ℝ≥0) : ℝ)

/-- Explicit `Finset.sup` formula for `ppacMeanMax`. -/
theorem ppacMeanMax_def :
    ppacMeanMax G m u η P =
      (((Finset.univ : Finset (PPACSourceIdx G m)).sup fun s ↦
        ‖ppacSourceMean G m u η P s‖₊ : ℝ≥0) : ℝ) := by rfl

/-- Explicit `Finset.sup` formula for `ppacVarMax`. -/
theorem ppacVarMax_def :
    ppacVarMax G m u η P =
      (((Finset.univ : Finset (PPACSourceIdx G m)).sup fun s ↦
        Real.toNNReal (ppacSourceVar G m u η P s) : ℝ≥0) : ℝ) := by rfl

/-- $\mu_{\max}$ is nonnegative. -/
theorem ppacMeanMax_nonneg : 0 ≤ ppacMeanMax G m u η P := NNReal.coe_nonneg _

/-- $\sigma_{\max}^2$ is nonnegative. -/
theorem ppacVarMax_nonneg : 0 ≤ ppacVarMax G m u η P := NNReal.coe_nonneg _

/-- Every randomness source satisfies $|\mu_s| \le \mu_{\max}$. -/
theorem abs_ppacSourceMean_le_ppacMeanMax (s : PPACSourceIdx G m) :
    |ppacSourceMean G m u η P s| ≤ ppacMeanMax G m u η P := by
  have hle := Finset.le_sup (f := fun t ↦ ‖ppacSourceMean G m u η P t‖₊) (Finset.mem_univ s)
  simpa [ppacMeanMax, Real.norm_eq_abs] using (NNReal.coe_le_coe.mpr hle)

/-- Every randomness source satisfies $\sigma_s^2 \le \sigma_{\max}^2$. -/
theorem ppacSourceVar_le_ppacVarMax (s : PPACSourceIdx G m) :
    ppacSourceVar G m u η P s ≤ ppacVarMax G m u η P := by
  have hnn : 0 ≤ ppacSourceVar G m u η P s := ProbabilityTheory.variance_nonneg _ _
  have hle := Finset.le_sup (f := fun t ↦ Real.toNNReal (ppacSourceVar G m u η P t))
    (Finset.mem_univ s)
  have hcoe := NNReal.coe_le_coe.mpr hle
  rwa [Real.coe_toNNReal _ hnn] at hcoe

/-- When $V$ is nonempty, some randomness source attains $|\mu_s| = \mu_{\max}$. -/
theorem exists_abs_ppacSourceMean_eq_ppacMeanMax [Nonempty V] :
    ∃ s : PPACSourceIdx G m, |ppacSourceMean G m u η P s| = ppacMeanMax G m u η P := by
  have hne : (Finset.univ : Finset (PPACSourceIdx G m)).Nonempty :=
    ⟨Sum.inl (Classical.arbitrary V), Finset.mem_univ _⟩
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (PPACSourceIdx G m)) hne
    fun t ↦ ‖ppacSourceMean G m u η P t‖₊
  exact ⟨s, by simpa [ppacMeanMax, Real.norm_eq_abs] using (congrArg ((↑) : ℝ≥0 → ℝ) hs).symm⟩

/-- When $V$ is nonempty, some randomness source attains $\sigma_s^2 = \sigma_{\max}^2$. -/
theorem exists_ppacSourceVar_eq_ppacVarMax [Nonempty V] :
    ∃ s : PPACSourceIdx G m, ppacSourceVar G m u η P s = ppacVarMax G m u η P := by
  have hne : (Finset.univ : Finset (PPACSourceIdx G m)).Nonempty :=
    ⟨Sum.inl (Classical.arbitrary V), Finset.mem_univ _⟩
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (PPACSourceIdx G m)) hne
    fun t ↦ Real.toNNReal (ppacSourceVar G m u η P t)
  have hnn : 0 ≤ ppacSourceVar G m u η P s := ProbabilityTheory.variance_nonneg _ _
  have hcoe := (congrArg ((↑) : ℝ≥0 → ℝ) hs).symm
  rw [Real.coe_toNNReal _ hnn] at hcoe
  exact ⟨s, hcoe⟩

end MomentBounds

end Moments

section ObservedData

/-- Index type for the $\Delta_i$ block of node $i$'s observed preparation data. -/
abbrev PPACDeltaRowIdx (G : SimpleGraph V) (m : V → V) (i : V) : Type _ :=
  Unit ⊕ { ℓ : V // G.Adj i ℓ ∧ ℓ ≠ m i }

/-- Index type for the $\Lambda_i$ block of node $i$'s incoming preparation fragments. -/
abbrev PPACLambdaRowIdx (G : SimpleGraph V) (i : V) : Type _ := { ℓ : V // G.Adj ℓ i }

/-- Index type for the stacked preparation-phase data $(\Delta_i, \Lambda_i)$ at node $i$. -/
abbrev PPACPrepRowIdx (G : SimpleGraph V) (m : V → V) (i : V) : Type _ :=
  PPACDeltaRowIdx G m i ⊕ PPACLambdaRowIdx G i

/-- Index type for node $i$'s finite-horizon observed data $\mathfrak{D}_i(t)$ up to time $t$. -/
abbrev PPACObsRowIdx (G : SimpleGraph V) (m : V → V) (i : V) (t : ℕ) : Type _ :=
  PPACPrepRowIdx G m i ⊕ ({ ℓ : V // G.Adj i ℓ } × Fin (t + 1))

/-- Index type for node $i$'s infinite-horizon observed data $\mathfrak{D}_i(\infty)$. -/
abbrev PPACObsInfRowIdx (G : SimpleGraph V) (m : V → V) (i : V) : Type _ :=
  PPACPrepRowIdx G m i ⊕ ({ ℓ : V // G.Adj i ℓ } × ℕ)

section ObservedCard

/-- The $\Lambda_i$ block at node $i$ has $\deg_G(i)$ rows. -/
theorem card_ppacLambdaRowIdx [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    Fintype.card (PPACLambdaRowIdx G i) = G.degree i := by
  let e : PPACLambdaRowIdx G i ≃ { ℓ : V // G.Adj i ℓ } :=
    ⟨fun ℓ ↦ ⟨ℓ.1, ℓ.2.symm⟩, fun ℓ ↦ ⟨ℓ.1, ℓ.2.symm⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, ← G.card_neighborFinset_eq_degree,
    Fintype.card_of_subtype (G.neighborFinset i) (fun ℓ ↦ G.mem_neighborFinset i ℓ)]

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Under a neighbor choice, the $\Delta_i$ block at node $i$ has $\deg_G(i)$ rows. -/
theorem card_ppacDeltaRowIdx {m : V → V} (hm : IsNeighborChoice G m) (i : V) :
    Fintype.card (PPACDeltaRowIdx G m i) = G.degree i := by
  let e : PPACDeltaRowIdx G m i ≃ { ℓ : V // G.Adj i ℓ } :=
    { toFun := fun | Sum.inl () => ⟨m i, hm i⟩ | Sum.inr ℓ => ⟨ℓ.1, ℓ.2.1⟩
      invFun := fun ℓ ↦ if h : ℓ.1 = m i then Sum.inl () else Sum.inr ⟨ℓ.1, ℓ.2, h⟩
      left_inv := fun | Sum.inl () => by simp | Sum.inr ⟨_, _, h2⟩ => by simp [h2]
      right_inv := fun ℓ ↦ by
        by_cases h : ℓ.1 = m i <;> [simp [h, Subtype.ext_iff]; simp [h]] }
  rw [Fintype.card_congr e, ← G.card_neighborFinset_eq_degree,
    Fintype.card_of_subtype (G.neighborFinset i) (fun ℓ ↦ G.mem_neighborFinset i ℓ)]

/-- Under a neighbor choice, the stacked preparation block at node $i$ has $2 \deg_G(i)$ rows. -/
theorem card_ppacPrepRowIdx {m : V → V} (hm : IsNeighborChoice G m) (i : V) :
    Fintype.card (PPACPrepRowIdx G m i) = 2 * G.degree i := by
  rw [Fintype.card_sum, card_ppacDeltaRowIdx G hm i, card_ppacLambdaRowIdx G i, two_mul]

end ObservedCard

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (m : V → V)

/-- Node $i$'s observed preparation-phase data vector
$\{u_i\} \times \{\Gamma_{i\ell}\}_{\ell \in N_i \setminus \{m_i\}} \times
\{\Gamma_{\ell i}\}_{\ell \in N_i}$. -/
noncomputable def ppacPrepVec (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ) (i : V) :
    PPACPrepRowIdx G m i → ℝ :=
  Sum.elim (Sum.elim (fun _ ↦ u i) fun ℓ ↦ ppacFragmentMatrix G m u η i ℓ.1)
    (fun ℓ ↦ ppacFragmentMatrix G m u η ℓ.1 i)

/-- Explicit `Sum.elim` formula for `ppacPrepVec`. -/
theorem ppacPrepVec_def (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ) (i : V) :
    ppacPrepVec G m u η i =
      Sum.elim (Sum.elim (fun _ ↦ u i) fun ℓ ↦ ppacFragmentMatrix G m u η i ℓ.1)
        (fun ℓ ↦ ppacFragmentMatrix G m u η ℓ.1 i) := by rfl
@[simp, grind =] theorem ppacPrepVec_inl_inl (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ) (i : V) :
    ppacPrepVec G m u η i (Sum.inl (Sum.inl ())) = u i := by rfl
@[simp, grind =] theorem ppacPrepVec_inl_inr (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ) (i : V)
    (ℓ : { ℓ : V // G.Adj i ℓ ∧ ℓ ≠ m i }) :
    ppacPrepVec G m u η i (Sum.inl (Sum.inr ℓ)) = ppacFragmentMatrix G m u η i ℓ.1 := by rfl
@[simp, grind =] theorem ppacPrepVec_inr (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ) (i : V)
    (ℓ : PPACLambdaRowIdx G i) :
    ppacPrepVec G m u η i (Sum.inr ℓ) = ppacFragmentMatrix G m u η ℓ.1 i := by rfl

/-- Node $i$'s finite-horizon observed data vector $\mathfrak{D}_i(t)$ up to iteration $t$. -/
noncomputable def ppacObsVec (W : Matrix V V ℝ) (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ)
    (i : V) (t : ℕ) : PPACObsRowIdx G m i t → ℝ :=
  Sum.elim (ppacPrepVec G m u η i) fun p ↦ ppacState G m W u η p.2.1 p.1.1

/-- Explicit `Sum.elim` formula for `ppacObsVec`. -/
theorem ppacObsVec_def (W : Matrix V V ℝ) (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ)
    (i : V) (t : ℕ) :
    ppacObsVec G m W u η i t =
      Sum.elim (ppacPrepVec G m u η i) fun p ↦ ppacState G m W u η p.2.1 p.1.1 := by rfl
@[simp, grind =] theorem ppacObsVec_inl (W : Matrix V V ℝ) (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ)
    (i : V) (t : ℕ) (r : PPACPrepRowIdx G m i) :
    ppacObsVec G m W u η i t (Sum.inl r) = ppacPrepVec G m u η i r := by rfl
@[simp, grind =] theorem ppacObsVec_inr (W : Matrix V V ℝ) (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ)
    (i : V) (t : ℕ) (p : { ℓ : V // G.Adj i ℓ } × Fin (t + 1)) :
    ppacObsVec G m W u η i t (Sum.inr p) = ppacState G m W u η p.2.1 p.1.1 := by rfl

/-- Node $i$'s infinite-horizon observed data vector $\mathfrak{D}_i(\infty)$. -/
noncomputable def ppacObsInfVec (W : Matrix V V ℝ) (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ)
    (i : V) : PPACObsInfRowIdx G m i → ℝ :=
  Sum.elim (ppacPrepVec G m u η i) fun p ↦ ppacState G m W u η p.2 p.1.1

/-- Explicit `Sum.elim` formula for `ppacObsInfVec`. -/
theorem ppacObsInfVec_def (W : Matrix V V ℝ) (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ) (i : V) :
    ppacObsInfVec G m W u η i =
      Sum.elim (ppacPrepVec G m u η i) fun p ↦ ppacState G m W u η p.2 p.1.1 := by rfl
@[simp, grind =] theorem ppacObsInfVec_inl (W : Matrix V V ℝ) (u : V → ℝ)
    (η : PPACNoiseIdx G m → ℝ) (i : V) (r : PPACPrepRowIdx G m i) :
    ppacObsInfVec G m W u η i (Sum.inl r) = ppacPrepVec G m u η i r := by rfl
@[simp, grind =] theorem ppacObsInfVec_inr (W : Matrix V V ℝ) (u : V → ℝ)
    (η : PPACNoiseIdx G m → ℝ) (i : V) (p : { ℓ : V // G.Adj i ℓ } × ℕ) :
    ppacObsInfVec G m W u η i (Sum.inr p) = ppacState G m W u η p.2 p.1.1 := by rfl

/-- Random-variable lift of node $i$'s finite-horizon observed data $\mathfrak{D}_i(t)$. -/
noncomputable def ppacObsRV (W : Matrix V V ℝ) (u : Ω → V → ℝ)
    (η : Ω → PPACNoiseIdx G m → ℝ) (i : V) (t : ℕ) (ω : Ω) :
    PPACObsRowIdx G m i t → ℝ := ppacObsVec G m W (u ω) (η ω) i t

/-- Explicit formula for `ppacObsRV` at sample point $\omega$. -/
theorem ppacObsRV_def (W : Matrix V V ℝ) (u : Ω → V → ℝ)
    (η : Ω → PPACNoiseIdx G m → ℝ) (i : V) (t : ℕ) (ω : Ω) :
    ppacObsRV G m W u η i t ω = ppacObsVec G m W (u ω) (η ω) i t := by rfl
@[simp, grind =] theorem ppacObsRV_apply (W : Matrix V V ℝ) (u : Ω → V → ℝ)
    (η : Ω → PPACNoiseIdx G m → ℝ) (i : V) (t : ℕ) (ω : Ω) (r : PPACObsRowIdx G m i t) :
    ppacObsRV G m W u η i t ω r = ppacObsVec G m W (u ω) (η ω) i t r := by rfl

/-- Random-variable lift of node $i$'s infinite-horizon observed data $\mathfrak{D}_i(\infty)$. -/
noncomputable def ppacObsInfRV (W : Matrix V V ℝ) (u : Ω → V → ℝ)
    (η : Ω → PPACNoiseIdx G m → ℝ) (i : V) (ω : Ω) : PPACObsInfRowIdx G m i → ℝ :=
  ppacObsInfVec G m W (u ω) (η ω) i

/-- Explicit formula for `ppacObsInfRV` at sample point $\omega$. -/
theorem ppacObsInfRV_def (W : Matrix V V ℝ) (u : Ω → V → ℝ)
    (η : Ω → PPACNoiseIdx G m → ℝ) (i : V) (ω : Ω) :
    ppacObsInfRV G m W u η i ω = ppacObsInfVec G m W (u ω) (η ω) i := by rfl
@[simp, grind =] theorem ppacObsInfRV_apply (W : Matrix V V ℝ) (u : Ω → V → ℝ)
    (η : Ω → PPACNoiseIdx G m → ℝ) (i : V) (ω : Ω) (r : PPACObsInfRowIdx G m i) :
    ppacObsInfRV G m W u η i ω r = ppacObsInfVec G m W (u ω) (η ω) i r := by rfl

/-- Finite-horizon privacy leakage $\pi_i^{(j)}(t) = \mathcal{I}(\mathfrak{D}_i(t); u_j)$ of
node $j$'s private value at node $i$ up to iteration $t$. -/
noncomputable def ppacPrivacyLeakage [MeasurableSpace Ω] (W : Matrix V V ℝ) (u : Ω → V → ℝ)
    (η : Ω → PPACNoiseIdx G m → ℝ) (P : Measure Ω) (i j : V) (t : ℕ) : ℝ≥0∞ :=
  InformationTheory.mutualInfoRV (ppacObsRV G m W u η i t) (fun ω ↦ u ω j) P

/-- Mutual-information formula for `ppacPrivacyLeakage`. -/
theorem ppacPrivacyLeakage_def [MeasurableSpace Ω] (W : Matrix V V ℝ) (u : Ω → V → ℝ)
    (η : Ω → PPACNoiseIdx G m → ℝ) (P : Measure Ω) (i j : V) (t : ℕ) :
    ppacPrivacyLeakage G m W u η P i j t =
      InformationTheory.mutualInfoRV (ppacObsRV G m W u η i t) (fun ω ↦ u ω j) P := by rfl

/-- Infinite-horizon privacy leakage $\pi_i^{(j)}(\infty) = \mathcal{I}(\mathfrak{D}_i(\infty);
u_j)$ of node $j$'s private value at node $i$. -/
noncomputable def ppacPrivacyLeakageInf [MeasurableSpace Ω] (W : Matrix V V ℝ) (u : Ω → V → ℝ)
    (η : Ω → PPACNoiseIdx G m → ℝ) (P : Measure Ω) (i j : V) : ℝ≥0∞ :=
  InformationTheory.mutualInfoRV (ppacObsInfRV G m W u η i) (fun ω ↦ u ω j) P

/-- Mutual-information formula for `ppacPrivacyLeakageInf`. -/
theorem ppacPrivacyLeakageInf_def [MeasurableSpace Ω] (W : Matrix V V ℝ) (u : Ω → V → ℝ)
    (η : Ω → PPACNoiseIdx G m → ℝ) (P : Measure Ω) (i j : V) :
    ppacPrivacyLeakageInf G m W u η P i j =
      InformationTheory.mutualInfoRV (ppacObsInfRV G m W u η i) (fun ω ↦ u ω j) P := by rfl

end ObservedData

end ProbabilisticModel

end Papers.arxiv_2202_09398
