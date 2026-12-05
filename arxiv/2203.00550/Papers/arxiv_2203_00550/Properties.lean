module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Stewart Fabila-Carrasco, Chao Tan,
   Javier Escudero, "Multivariate permutation entropy, a Cartesian graph product approach",
   arXiv:2203.00550, https://arxiv.org/abs/2203.00550. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00550.Baselines
public import Papers.arxiv_2203_00550.SignalGraph

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reductions, Asymptotics, and Dynamical-System Benchmarks for $\mathrm{MPE}_G$

This module formalizes (under standard Lean axioms) Proposition 1 and the discrete-time Hénon
dynamical-system signal model from John Stewart Fabila-Carrasco, Chao Tan, and Javier Escudero,
*Multivariate permutation entropy, a Cartesian graph product approach* (`arXiv:2203.00550v1`):

1. **Proposition 1(1) — Single-channel reduction ($p = 1$)**:
   `multivariatePermEntropy_single_channel` and `multivariatePermEntropyDefault_single_channel`,
   proving $\mathrm{MPE}_G(U, m, L) = \mathrm{PE}(U_{\cdot, 0}, m, L)$ whenever $p = 1$, $m \ge 1$,
   and the single-channel interaction digraph is loopless.
2. **Proposition 1(2) — Single-time-sample reduction ($n = 1$)**:
   `multivariatePermEntropy_single_sample`, proving
   $\mathrm{MPE}_G(U, m, L) = \mathrm{PE}_{I_p}(U_{0, \cdot}, m, L)$ for every $n = 1$ snapshot and
   channel-interaction digraph $I_p$.
3. **Proposition 1(3) — Isolated-channels reduction ($I_p = \bot$)**:
   `multivariatePermEntropy_bot_eq_multivariateBlockPermEntropy`, proving
   $\mathrm{MPE}_G(U, m, L) = \mathrm{MMPE}(U, m, L)$ when $I_p$ consists of $p$ isolated vertices
   and $m \ge 1$.
4. **Proposition 1(4) — Directed-path channel graph ($I_p = \vec{P}_p$) and 2D directed grid**:
   `directedGridDigraph` ($\vec{P}_n \square \vec{P}_p$), exact $r$-step walk out-neighborhood and
   active-vertex characterizations, reduction to $\mathrm{PE}_{\vec{P}_n \square \vec{P}_p}$, and a
   concrete separation witness showing why $\mathrm{MPE}_G(U) \approx \mathrm{PE}_{2\mathrm{D}}$
   is approximate rather than an exact identity.
5. **Proposition 1(5) — Identical channels ($U(t, s) = x(t)$)**:
   `replicateChannels`, exact interior ordinal-pattern agreement at $m = 2, L = 1$ for every
   loopless channel digraph $I_p$, the quantitative $1 / n$ pattern-frequency boundary bound
   `abs_patternFreq_replicateChannels_sub_le`, and asymptotic convergence
   `tendsto_abs_multivariatePermEntropy_replicateChannels_sub_zero` ($|\mathrm{MPE}_G(U_n, 2, 1) -
   \mathrm{PE}(x_n, 2, 1)| \to 0$ as $n \to \infty$).
6. **Section V-A — Hénon map trajectory model and non-vacuity benchmarks**:
   `henonStep`, `henonOrbit`, `henonSignal`, $[0, 1]$ entropy bounds, and concrete non-degenerate
   intended-domain checks distinguishing $\mathrm{MPE}_G$ from $\mathrm{MMPE}$.

## Main declarations

- `Papers.arxiv_2203_00550.multivariatePermEntropy_single_channel`,
  `Papers.arxiv_2203_00550.multivariatePermEntropyDefault_single_channel`.
- `Papers.arxiv_2203_00550.multivariatePermEntropy_single_sample`.
- `Papers.arxiv_2203_00550.multivariatePermEntropy_bot_eq_multivariateBlockPermEntropy`.
- `Papers.arxiv_2203_00550.directedGridDigraph`,
  `Papers.arxiv_2203_00550.mem_walkOutFinset_directedGridDigraph_iff`,
  `Papers.arxiv_2203_00550.graphActiveVertices_directedGridDigraph`,
  `Papers.arxiv_2203_00550.directedGrid_permEntropy_ne_twoDimPermutationEntropy`.
- `Papers.arxiv_2203_00550.replicateChannels`,
  `Papers.arxiv_2203_00550.ordinalPattern_graphEmbeddingVec_replicateChannels_two_one`,
  `Papers.arxiv_2203_00550.abs_patternFreq_replicateChannels_sub_le`,
  `Papers.arxiv_2203_00550.tendsto_abs_multivariatePermEntropy_replicateChannels_sub_zero`,
  `Papers.arxiv_2203_00550.tendsto_abs_multivariatePermEntropyDefault_replicateChannels_sub_zero`.
- `Papers.arxiv_2203_00550.henonStep`, `Papers.arxiv_2203_00550.henonOrbit`,
  `Papers.arxiv_2203_00550.henonSignal`,
  `Papers.arxiv_2203_00550.henonSignal_permEntropy_mem_Icc`,
  `Papers.arxiv_2203_00550.multivariatePermEntropyDefault_ne_block_witness`.

## Source correspondence

In `Graph_product_Final.tex`:
- Section IV, Proposition 1(1) (, line 256):
  `multivariatePermEntropy_single_channel`, `multivariatePermEntropyDefault_single_channel`.
- Section IV, Proposition 1(2) (, line 257): `multivariatePermEntropy_single_sample`.
- Section IV, Proposition 1(3) (, line 258):
  `multivariatePermEntropy_bot_eq_multivariateBlockPermEntropy`.
- Section IV, Proposition 1(4) (, lines 259, 267): `directedGridDigraph`,
  `mem_walkOutFinset_directedGridDigraph_iff`, `graphActiveVertices_directedGridDigraph`,
  `directedGrid_permEntropy_ne_twoDimPermutationEntropy`.
- Section IV, Proposition 1(5) (, lines 260, 268): `replicateChannels`,
  `ordinalPattern_graphEmbeddingVec_replicateChannels_two_one`,
  `abs_patternFreq_replicateChannels_sub_le`,
  `tendsto_abs_multivariatePermEntropy_replicateChannels_sub_zero`,
  `tendsto_abs_multivariatePermEntropyDefault_replicateChannels_sub_zero`.
- Section V-A (, lines 295–316): `henonStep`, `henonOrbit`, `henonSignal`,
  `henonSignal_permEntropy_mem_Icc`, `multivariatePermEntropyDefault_ne_block_witness`.

## Formalization Notes

- Section IV, Proposition 1(2) (, line 257): writes "If $s = 1$, then
  $\mathrm{MPE}_G(\mathbf{U}) = \mathrm{PE}_G$"; in the paper's indexing
  $\mathbf{U} = \{u_{t, s}\}_{t = 1, \dots, n}^{s = 1, \dots, p}$, $p$ is the channel count and
  $n$ is the number of time samples, so a single time slice corresponds to $n = 1$ (formalized
  in `multivariatePermEntropy_single_sample`).
-/

@[expose] public section

namespace Papers.arxiv_2203_00550

open PaperLib.InformationTheory Filter Finset Function
open scoped BigOperators Topology

/-! ### 1. Proposition 1(1)–(3): Exact reductions for $p = 1$, $n = 1$, and $I_p = \bot$ -/

section ExactReductions

/-- **Proposition 1(1) (Single-channel reduction, $p = 1$)**: for a single-channel multivariate
signal $U : \mathrm{Fin}\,n \times \mathrm{Fin}\,1 \to \mathbb{R}$ with any loopless
channel-interaction digraph $I$ on `Fin 1` and embedding dimension $m \ge 1$,
$\mathrm{MPE}_G(U, m, L) = \mathrm{PE}(U_{\cdot, 0}, m, L)$. -/
theorem multivariatePermEntropy_single_channel {n m L : ℕ} (hm : 1 ≤ m)
    {I : Digraph (Fin 1)} (hI : I.IsLoopless) (U : Fin n × Fin 1 → ℝ) :
    multivariatePermEntropy I U m L = permutationEntropy (channelSeries U 0) m L := by
  let φ : (Digraph.orientedPath n).Iso ((Digraph.orientedPath n).boxProd I) :=
    (Digraph.boxProdUniqueRight (Digraph.orientedPath n) hI).symm
  rw [multivariatePermEntropy_def, multivariateSignalDigraph_def,
    graphPermutationEntropy_iso φ U m L,
    graphPermutationEntropy_orientedPath_eq_permutationEntropy hm]
  congr 1

/-- **Proposition 1(1) (Default single-channel reduction)**: for $p = 1$ and $m \ge 1$,
`multivariatePermEntropyDefault U m L` coincides with univariate `permutationEntropy` of the sole
channel. -/
theorem multivariatePermEntropyDefault_single_channel {n m L : ℕ} (hm : 1 ≤ m)
    (U : Fin n × Fin 1 → ℝ) :
    multivariatePermEntropyDefault U m L = permutationEntropy (channelSeries U 0) m L :=
  multivariatePermEntropy_single_channel hm (isLoopless_defaultChannelInteraction 1) U

/-- **Proposition 1(2) (Single-time-sample reduction, $n = 1$)**: for a single-sample
multivariate snapshot $U : \mathrm{Fin}\,1 \times \mathrm{Fin}\,p \to \mathbb{R}$ and any
channel-interaction digraph $I$ on `Fin p`, $\mathrm{MPE}_G(U, m, L) = \mathrm{PE}_I(U_{0, \cdot},
m, L)$. -/
theorem multivariatePermEntropy_single_sample {p m L : ℕ} (I : Digraph (Fin p))
    (U : Fin 1 × Fin p → ℝ) :
    multivariatePermEntropy I U m L = graphPermutationEntropy I (fun s ↦ U (0, s)) m L := by
  let φ : I.Iso ((Digraph.orientedPath 1).boxProd I) :=
    (Digraph.boxProdUniqueLeft (Digraph.isOriented_orientedPath 1).isLoopless I).symm
  rw [multivariatePermEntropy_def, multivariateSignalDigraph_def,
    graphPermutationEntropy_iso φ U m L]
  congr 1

/-- In `multivariateSignalDigraph n ⊥`, when $t + r < n$, the $r$-walk out-neighborhood of
$(t, s)$ is the singleton $\{(t + r, s)\}$. -/
theorem walkOutFinset_multivariateSignalDigraph_bot_of_lt {n p r : ℕ} (t : Fin n) (s : Fin p)
    (h : t.val + r < n) :
    (multivariateSignalDigraph n (⊥ : Digraph (Fin p))).walkOutFinset r (t, s) =
      {(⟨t.val + r, h⟩, s)} := by
  ext ⟨t', s'⟩
  rw [Digraph.mem_walkOutFinset_iff, multivariateSignalDigraph_def,
    Digraph.mem_walkOutSet_orientedPath_boxProd_bot_iff, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨ht, rfl⟩
    exact ⟨Fin.ext ht.symm, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

/-- In `multivariateSignalDigraph n ⊥`, when $t + r \ge n$, the $r$-walk out-neighborhood of
$(t, s)$ is empty. -/
theorem walkOutFinset_multivariateSignalDigraph_bot_of_le {n p r : ℕ} (t : Fin n) (s : Fin p)
    (h : n ≤ t.val + r) :
    (multivariateSignalDigraph n (⊥ : Digraph (Fin p))).walkOutFinset r (t, s) = ∅ := by
  ext ⟨t', s'⟩
  rw [Digraph.mem_walkOutFinset_iff, multivariateSignalDigraph_def,
    Digraph.mem_walkOutSet_orientedPath_boxProd_bot_iff]
  simp only [Finset.notMem_empty, iff_false, not_and]
  intro ht
  have ht' : t'.val < n := t'.isLt
  omega

/-- In `multivariateSignalDigraph n ⊥`, the $r$-walk out-neighborhood of $(t, s)$ is nonempty if
and only if $t + r < n$. -/
theorem nonempty_walkOutFinset_multivariateSignalDigraph_bot_iff {n p r : ℕ} (q : Fin n × Fin p) :
    ((multivariateSignalDigraph n (⊥ : Digraph (Fin p))).walkOutFinset r q).Nonempty ↔
      q.1.val + r < n := by
  rcases q with ⟨t, s⟩
  constructor
  · rintro ⟨q', hq'⟩
    rw [Digraph.mem_walkOutFinset_iff, multivariateSignalDigraph_def,
      Digraph.mem_walkOutSet_orientedPath_boxProd_bot_iff] at hq'
    have hlt : q'.1.val < n := q'.1.isLt
    omega
  · intro h
    rw [walkOutFinset_multivariateSignalDigraph_bot_of_lt t s h]
    exact Finset.singleton_nonempty _

/-- For $m \ge 1$, the active vertices of `multivariateSignalDigraph n ⊥` are precisely the
channel-window pairs `timeEmbeddingWindows n m L ×ˢ Finset.univ`. -/
theorem graphActiveVertices_multivariateSignalDigraph_bot {n p m L : ℕ} (hm : 1 ≤ m) :
    graphActiveVertices (multivariateSignalDigraph n (⊥ : Digraph (Fin p))) m L =
      timeEmbeddingWindows n m L ×ˢ (Finset.univ : Finset (Fin p)) := by
  ext ⟨t, s⟩
  simp only [mem_graphActiveVertices_iff, Finset.mem_product, mem_timeEmbeddingWindows_iff,
    Finset.mem_univ, and_true, nonempty_walkOutFinset_multivariateSignalDigraph_bot_iff]
  constructor
  · intro hall
    exact hall (m - 1) (by omega)
  · intro ht k hk
    have hkL : k * L ≤ (m - 1) * L := Nat.mul_le_mul_right L (Nat.le_sub_one_of_lt hk)
    omega

/-- At every admissible window $t \in \mathrm{timeEmbeddingWindows}\,n\,m\,L$, the graph embedding
vector on `multivariateSignalDigraph n ⊥` at $(t, s)$ coincides with the univariate embedding
vector of channel $s$ at $t$. -/
theorem graphEmbeddingVec_multivariateSignalDigraph_bot_eq {n p m L : ℕ}
    (U : Fin n × Fin p → ℝ) {t : Fin n} (ht : t ∈ timeEmbeddingWindows n m L) (s : Fin p) :
    graphEmbeddingVec (multivariateSignalDigraph n (⊥ : Digraph (Fin p))) U m L (t, s) =
      timeEmbeddingVec (channelSeries U s) m L t := by
  funext k
  have hlt : t.val + k.val * L < n := add_mul_lt_of_mem_timeEmbeddingWindows ht k
  rw [graphEmbeddingVec_apply, graphWalkMean_def,
    walkOutFinset_multivariateSignalDigraph_bot_of_lt t s hlt,
    timeEmbeddingVec_of_mem_windows _ ht k, channelSeries_apply]
  simp

/-- **Proposition 1(3) (Isolated-channels reduction, $I_p = \bot$)**: when the channel-interaction
graph consists of $p$ isolated vertices ($I_p = \bot$) and $m \ge 1$, graph-product multivariate
permutation entropy coincides identically with block multivariate permutation entropy
$\mathrm{MMPE}$. -/
theorem multivariatePermEntropy_bot_eq_multivariateBlockPermEntropy {n p m L : ℕ} (hm : 1 ≤ m)
    (U : Fin n × Fin p → ℝ) :
    multivariatePermEntropy (⊥ : Digraph (Fin p)) U m L = multivariateBlockPermEntropy U m L := by
  rw [multivariatePermEntropy_def, graphPermutationEntropy_def, multivariateBlockPermEntropy_def,
    mmpePatternFreq_def]
  congr 1
  refine patternFreq_congr (graphActiveVertices_multivariateSignalDigraph_bot hm) fun q hq ↦ ?_
  rw [graphActiveVertices_multivariateSignalDigraph_bot hm, Finset.mem_product] at hq
  rcases q with ⟨t, s⟩
  rw [graphEmbeddingVec_multivariateSignalDigraph_bot_eq U hq.1 s]

end ExactReductions

/-! ### 2. Proposition 1(4): Directed-path channel graph ($I_p = \vec{P}_p$) and 2D grid -/

section DirectedGridComparison

/-- Two-dimensional $(n \times p)$ directed grid digraph $\vec{P}_n \square \vec{P}_p$ obtained
when the channel-interaction digraph is the directed path $I_p = \vec{P}_p$. -/
def directedGridDigraph (n p : ℕ) : Digraph (Fin n × Fin p) :=
  multivariateSignalDigraph n (Digraph.orientedPath p)

/-- Definitional unfolding of `directedGridDigraph`. -/
lemma directedGridDigraph_def (n p : ℕ) :
    directedGridDigraph n p = multivariateSignalDigraph n (Digraph.orientedPath p) := rfl

/-- Exact characterization of $r$-step walk out-neighborhoods in `directedGridDigraph n p`:
$q_2 = (t_2, s_2)$ is reachable from $q_1 = (t_1, s_1)$ in $r$ steps if and only if $t_1 \le t_2$,
$s_1 \le s_2$, and $(t_2 - t_1) + (s_2 - s_1) = r$. -/
theorem mem_walkOutFinset_directedGridDigraph_iff {n p r : ℕ} {q₁ q₂ : Fin n × Fin p} :
    q₂ ∈ (directedGridDigraph n p).walkOutFinset r q₁ ↔
      q₁.1.val ≤ q₂.1.val ∧ q₁.2.val ≤ q₂.2.val ∧
        (q₂.1.val - q₁.1.val) + (q₂.2.val - q₁.2.val) = r := by
  rw [Digraph.mem_walkOutFinset_iff, directedGridDigraph_def, multivariateSignalDigraph_def,
    Digraph.mem_walkOutSet_orientedPath_boxProd_orientedPath_iff]

/-- On `directedGridDigraph n p` ($n, p \ge 1$), the $r$-step walk out-neighborhood of $(t, s)$ is
nonempty if and only if $t + s + r < n + p - 1$. -/
theorem nonempty_walkOutFinset_directedGridDigraph_iff {n p r : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    (q : Fin n × Fin p) :
    ((directedGridDigraph n p).walkOutFinset r q).Nonempty ↔ q.1.val + q.2.val + r < n + p - 1 := by
  constructor
  · rintro ⟨q₂, hq₂⟩
    obtain ⟨h₁, h₂, hsum⟩ := mem_walkOutFinset_directedGridDigraph_iff.mp hq₂
    have hq₂₁ : q₂.1.val < n := q₂.1.isLt
    have hq₂₂ : q₂.2.val < p := q₂.2.isLt
    omega
  · intro hlt
    let d₁ : ℕ := min r (n - 1 - q.1.val)
    let d₂ : ℕ := r - d₁
    have h₁ : q.1.val + d₁ < n := by omega
    have h₂ : q.2.val + d₂ < p := by omega
    refine ⟨(⟨q.1.val + d₁, h₁⟩, ⟨q.2.val + d₂, h₂⟩), ?_⟩
    rw [mem_walkOutFinset_directedGridDigraph_iff]
    dsimp only [d₁, d₂]
    omega

/-- For $m \ge 1$ and $n, p \ge 1$, the active vertex set of `directedGridDigraph n p` consists of
all $(t, s)$ with $t + s + (m - 1) L < n + p - 1$. -/
theorem graphActiveVertices_directedGridDigraph {n p m L : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hp : 1 ≤ p) :
    graphActiveVertices (directedGridDigraph n p) m L =
      Finset.univ.filter (fun q : Fin n × Fin p ↦ q.1.val + q.2.val + (m - 1) * L < n + p - 1) := by
  ext q
  simp only [mem_graphActiveVertices_iff, Finset.mem_filter, Finset.mem_univ, true_and,
    nonempty_walkOutFinset_directedGridDigraph_iff hn hp]
  constructor
  · intro hall
    exact hall (m - 1) (by omega)
  · intro hq k hk
    have hkL : k * L ≤ (m - 1) * L := Nat.mul_le_mul_right L (Nat.le_sub_one_of_lt hk)
    omega

/-- **Proposition 1(4) (Grid reduction)**: when $I_p = \vec{P}_p$, $\mathrm{MPE}_G(U, m, L)$
reduces to graph permutation entropy on the $(n \times p)$ directed grid `directedGridDigraph n p`.
-/
theorem multivariatePermEntropy_directedPath_eq_grid {n p : ℕ} (U : Fin n × Fin p → ℝ)
    (m L : ℕ) :
    multivariatePermEntropy (Digraph.orientedPath p) U m L =
      graphPermutationEntropy (directedGridDigraph n p) U m L := rfl

/-- **Proposition 1(4) (Approximate vs. exact distinction with $\mathrm{PE}_{2\mathrm{D}}$)**:
on a $2 \times 2$ grid signal, $\mathrm{MPE}_G$ with $I_2 = \vec{P}_2$ ($m = 2, L = 1$) averages
diagonal walk shells across $3$ active vertices and takes a strictly positive value, whereas
$2 \times 2$ rectangular patch entropy $\mathrm{PE}_{2\mathrm{D}}$ ($m_1 = m_2 = 2, L_1 = L_2 = 1$)
has a single patch and vanishes. -/
theorem directedGrid_permEntropy_ne_twoDimPermutationEntropy :
    let U : Fin 2 × Fin 2 → ℝ := fun q ↦ if q = (0, 0) then 1 else 0
    twoDimPermutationEntropy U 2 2 1 1 = 0 ∧
      0 < multivariatePermEntropy (Digraph.orientedPath 2) U 2 1 ∧
      multivariatePermEntropy (Digraph.orientedPath 2) U 2 1 ≠
        twoDimPermutationEntropy U 2 2 1 1 := by
  intro U
  have h2d : twoDimPermutationEntropy U 2 2 1 1 = 0 := by
    have hwin : twoDimEmbeddingWindows 2 2 2 2 1 1 = ({(0, 0)} : Finset (Fin 2 × Fin 2)) := by
      ext ⟨t, s⟩
      fin_cases t <;> fin_cases s <;> simp
    rw [twoDimPermutationEntropy_def, hwin]
    exact normalizedPermEntropy_patternFreq_eq_zero_of_const _ _
      (ordinalPattern (twoDimEmbeddingVec U 2 2 1 1 (0, 0))) fun q hq ↦ by
      rw [Finset.mem_singleton.mp hq]
  have hact : graphActiveVertices (directedGridDigraph 2 2) 2 1 =
      ({(0, 0), (0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)) := by
    rw [graphActiveVertices_directedGridDigraph (by omega) (by omega) (by omega)]
    ext ⟨t, s⟩
    fin_cases t <;> fin_cases s <;> decide
  have hS : (graphActiveVertices (directedGridDigraph 2 2) 2 1).Nonempty := by
    rw [hact]
    exact ⟨(0, 0), by simp⟩
  have hpat00 : ordinalPattern (graphEmbeddingVec (directedGridDigraph 2 2) U 2 1 (0, 0)) =
      Fin.revPerm := by
    refine ordinalPattern_eq_revPerm_of_strictAnti fun j₁ j₂ hj ↦ ?_
    have hw1 : (directedGridDigraph 2 2).walkOutFinset 1 (0, 0) = {(1, 0), (0, 1)} := by
      ext ⟨a, b⟩
      rw [mem_walkOutFinset_directedGridDigraph_iff]
      fin_cases a <;> fin_cases b <;> decide
    fin_cases j₁ <;> fin_cases j₂ <;>
      simp only [Fin.isValue, Fin.mk_one, graphEmbeddingVec_apply, Fin.coe_ofNat_eq_mod,
        Nat.mod_succ, mul_one, Fin.zero_eta, Nat.zero_mod, graphWalkMean_zero, gt_iff_lt,
        lt_self_iff_false] at hj ⊢
    all_goals try omega
    rw [graphWalkMean_def, hw1]
    simp [U]
  have hpat10 : ordinalPattern (graphEmbeddingVec (directedGridDigraph 2 2) U 2 1 (1, 0)) = 1 := by
    refine ordinalPattern_eq_one_iff_monotone.mpr fun j₁ j₂ hj ↦ ?_
    have hw1 : (directedGridDigraph 2 2).walkOutFinset 1 (1, 0) = {(1, 1)} := by
      ext ⟨a, b⟩
      rw [mem_walkOutFinset_directedGridDigraph_iff]
      fin_cases a <;> fin_cases b <;> decide
    fin_cases j₁ <;> fin_cases j₂ <;>
      simp only [Fin.isValue, Fin.zero_eta, graphEmbeddingVec_apply, Fin.coe_ofNat_eq_mod,
        Nat.zero_mod, mul_one, graphWalkMean_zero, Fin.mk_one, Nat.mod_succ, ge_iff_le,
        le_refl] at hj ⊢
    all_goals try omega
    rw [graphWalkMean_def, hw1]
    simp [U]
  have hrev_ne : (Fin.revPerm : Equiv.Perm (Fin 2)) ≠ 1 := by
    intro h
    have h0 : (Fin.revPerm : Equiv.Perm (Fin 2)) 0 = (1 : Equiv.Perm (Fin 2)) 0 :=
      congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) h
    revert h0
    decide
  have hne0 : multivariatePermEntropy (Digraph.orientedPath 2) U 2 1 ≠ 0 := by
    rw [multivariatePermEntropy_directedPath_eq_grid, graphPermutationEntropy_def,
      ne_eq, normalizedPermEntropy_patternFreq_eq_zero_iff (by omega) hS]
    rintro ⟨π, hπ⟩
    have h00_mem : (0, 0) ∈ graphActiveVertices (directedGridDigraph 2 2) 2 1 := by
      rw [hact]
      simp
    have h10_mem : (1, 0) ∈ graphActiveVertices (directedGridDigraph 2 2) 2 1 := by
      rw [hact]
      simp
    have e00 := hπ (0, 0) h00_mem
    have e10 := hπ (1, 0) h10_mem
    rw [hpat00] at e00
    rw [hpat10] at e10
    exact hrev_ne (e00.trans e10.symm)
  have hpos : 0 < multivariatePermEntropy (Digraph.orientedPath 2) U 2 1 :=
    lt_of_le_of_ne (multivariatePermEntropy_nonneg _ U 2 1) hne0.symm
  refine ⟨h2d, hpos, ?_⟩
  rw [h2d]
  exact hne0

end DirectedGridComparison

/-! ### 3. Proposition 1(5): Identical channels $U(t, s) = x(t)$ and asymptotic convergence -/

section IdenticalChannelsAsymptotic

/-- Replicate a univariate time series $x : \mathrm{Fin}\,n \to \mathbb{R}$ across $p$ identical
channels $U(t, s) = x(t)$. -/
def replicateChannels (p : ℕ) {n : ℕ} (x : Fin n → ℝ) : Fin n × Fin p → ℝ :=
  fun q ↦ x q.1

/-- Definitional unfolding of `replicateChannels`. -/
lemma replicateChannels_def (p : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    replicateChannels p x = fun q ↦ x q.1 := rfl

@[simp, grind =]
theorem replicateChannels_apply (p : ℕ) {n : ℕ} (x : Fin n → ℝ) (q : Fin n × Fin p) :
    replicateChannels p x q = x q.1 := rfl

/-- When $I_p = \bot$ ($p \ge 1, m \ge 1$), replicating $x$ across $p$ isolated channels recovers
$\mathrm{PE}(x, m, L)$ identically. -/
theorem multivariatePermEntropy_bot_replicateChannels {n p m L : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p)
    (x : Fin n → ℝ) :
    multivariatePermEntropy (⊥ : Digraph (Fin p)) (replicateChannels p x) m L =
      permutationEntropy x m L := by
  rw [multivariatePermEntropy_bot_eq_multivariateBlockPermEntropy hm,
    multivariateBlockPermEntropy_def, mmpePatternFreq_def, permutationEntropy_def]
  congr 1
  have hP : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  exact patternFreq_product_left (timeEmbeddingWindows n m L) hP
    (fun t ↦ ordinalPattern (timeEmbeddingVec x m L t))

/-- Exact $1$-step walk out-neighborhood of $(t, s)$ in `multivariateSignalDigraph n I` when
$t + 1 < n$. -/
theorem walkOutFinset_one_multivariateSignalDigraph_of_lt {n p : ℕ} (I : Digraph (Fin p))
    [DecidableRel I.Adj] (t : Fin n) (s : Fin p) (ht : t.val + 1 < n) :
    (multivariateSignalDigraph n I).walkOutFinset 1 (t, s) =
      insert (⟨t.val + 1, ht⟩, s)
        ((Finset.univ.filter (fun s' : Fin p ↦ I.Adj s s')).image (fun s' ↦ (t, s'))) := by
  ext ⟨t', s'⟩
  rw [Digraph.mem_walkOutFinset_iff, Digraph.walkOutSet_one, Digraph.mem_outNeighborSet_iff,
    multivariateSignalDigraph_adj, Finset.mem_insert, Prod.mk.injEq, Finset.mem_image]
  constructor
  · rintro (⟨ht1, rfl⟩ | ⟨rfl, hadj⟩)
    · exact Or.inl ⟨Fin.ext ht1.symm, rfl⟩
    · exact Or.inr ⟨s', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨w, hw, hpair⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · cases hpair
      exact Or.inr ⟨rfl, (Finset.mem_filter.mp hw).2⟩

/-- Exact $1$-step walk out-neighborhood mean of `replicateChannels p x` at any non-terminal time
$t$ ($t + 1 < n$): $y_{(t, s)}^{(1)} = (x_{t + 1} + d^+_I(s)\,x_t) / (1 + d^+_I(s))$. -/
theorem graphWalkMean_one_replicateChannels_of_lt {n p : ℕ} (I : Digraph (Fin p))
    (x : Fin n → ℝ) (t : Fin n) (s : Fin p) (ht : t.val + 1 < n) :
    graphWalkMean (multivariateSignalDigraph n I) (replicateChannels p x) 1 (t, s) =
      (x ⟨t.val + 1, ht⟩ + (I.outDegree s : ℝ) * x t) / (1 + (I.outDegree s : ℝ)) := by
  classical
  let D := multivariateSignalDigraph n I
  let N_ch : Finset (Fin n × Fin p) :=
    (Finset.univ.filter (fun s' : Fin p ↦ I.Adj s s')).image (fun s' ↦ (t, s'))
  have hnotmem : (⟨t.val + 1, ht⟩, s) ∉ N_ch := by
    simp only [N_ch, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.mk.injEq, Fin.ext_iff]
    rintro ⟨s', _, hts, _⟩
    omega
  have hinj : Set.InjOn (fun s' : Fin p ↦ (t, s'))
      (Finset.univ.filter (fun s' : Fin p ↦ I.Adj s s')) :=
    fun _ _ _ _ h ↦ (Prod.mk.inj h).2
  have hcard_ch : #N_ch = I.outDegree s := by
    rw [Finset.card_image_of_injOn hinj, ← Digraph.outDegree_eq_card_filter]
  have hw1 : D.walkOutFinset 1 (t, s) = insert (⟨t.val + 1, ht⟩, s) N_ch :=
    walkOutFinset_one_multivariateSignalDigraph_of_lt I t s ht
  have hcard : #(D.walkOutFinset 1 (t, s)) = 1 + I.outDegree s := by
    rw [hw1, Finset.card_insert_of_notMem hnotmem, hcard_ch, add_comm]
  have hsum_ch : ∑ q ∈ N_ch, replicateChannels p x q = (I.outDegree s : ℝ) * x t := by
    rw [Finset.sum_image hinj]
    simp [← Digraph.outDegree_eq_card_filter, mul_comm]
  rw [graphWalkMean_def, hcard, hw1, Finset.sum_insert hnotmem, hsum_ch]
  simp [Nat.cast_add]

/-- **Interior ordinal-pattern preservation ($m = 2, L = 1$)**: for **every** channel-interaction
digraph $I$ on `Fin p`, every channel $s \in \mathrm{Fin}\,p$, and every non-terminal time index
$t \in W_{n, 2, 1}$ ($t + 1 < n$), the graph embedding vector of `replicateChannels p x` at
$(t, s)$ induces the exact same ordinal pattern as the univariate embedding vector of $x$ at $t$.
-/
theorem ordinalPattern_graphEmbeddingVec_replicateChannels_two_one {n p : ℕ} (I : Digraph (Fin p))
    (x : Fin n → ℝ) {t : Fin n} (ht : t ∈ timeEmbeddingWindows n 2 1) (s : Fin p) :
    ordinalPattern
      (graphEmbeddingVec (multivariateSignalDigraph n I) (replicateChannels p x) 2 1 (t, s)) =
      ordinalPattern (timeEmbeddingVec x 2 1 t) := by
  have ht1 : t.val + 1 < n := by
    have := mem_timeEmbeddingWindows_iff.mp ht
    omega
  refine ordinalPattern_eq_of_lt_iff fun i j ↦ ?_
  have hy0 :
      graphEmbeddingVec (multivariateSignalDigraph n I) (replicateChannels p x) 2 1 (t, s) 0 =
        x t := by
    simp [graphEmbeddingVec_apply, graphWalkMean_zero]
  have hy1 :
      graphEmbeddingVec (multivariateSignalDigraph n I) (replicateChannels p x) 2 1 (t, s) 1 =
        (x ⟨t.val + 1, ht1⟩ + (I.outDegree s : ℝ) * x t) / (1 + (I.outDegree s : ℝ)) := by
    simpa [graphEmbeddingVec_apply] using graphWalkMean_one_replicateChannels_of_lt I x t s ht1
  have hx0 : timeEmbeddingVec x 2 1 t 0 = x t := by
    rw [timeEmbeddingVec_of_mem_windows x ht 0]
    simp
  have hx1 : timeEmbeddingVec x 2 1 t 1 = x ⟨t.val + 1, ht1⟩ := by
    rw [timeEmbeddingVec_of_mem_windows x ht 1]
    simp
  have hden : (0 : ℝ) < 1 + (I.outDegree s : ℝ) := by
    have hd : (0 : ℝ) ≤ (I.outDegree s : ℝ) := Nat.cast_nonneg _
    linarith
  fin_cases i <;> fin_cases j <;> simp only [lt_self_iff_false, Fin.zero_eta, Fin.mk_one,
    hy0, hy1, hx0, hx1]
  · rw [lt_div_iff₀ hden]
    constructor <;> intro h <;> nlinarith
  · rw [div_lt_iff₀ hden]
    constructor <;> intro h <;> nlinarith

/-- **Proposition 1(5) (Quantitative $1 / n$ pattern-frequency boundary bound)**: for $p \ge 1$,
$n \ge 2$, any sink-free channel-interaction digraph $I$ on `Fin p`, and any signal
$x : \mathrm{Fin}\,n \to \mathbb{R}$, the empirical ordinal-pattern frequencies at $(m, L) = (2, 1)$
on $\vec{P}_n \square I$ and on $\vec{P}_n$ differ by at most $1 / n$ for every
$\pi \in \mathfrak{S}_2$. -/
theorem abs_patternFreq_replicateChannels_sub_le {n p : ℕ} (hn : 2 ≤ n) (hp : 1 ≤ p)
    {I : Digraph (Fin p)} (hI : ∀ s : Fin p, ∃ s' : Fin p, I.Adj s s')
    (x : Fin n → ℝ) (π : Equiv.Perm (Fin 2)) :
    |patternFreq (graphActiveVertices (multivariateSignalDigraph n I) 2 1)
        (fun q ↦ ordinalPattern
          (graphEmbeddingVec (multivariateSignalDigraph n I) (replicateChannels p x) 2 1 q)) π -
      patternFreq (timeEmbeddingWindows n 2 1)
        (fun t ↦ ordinalPattern (timeEmbeddingVec x 2 1 t)) π| ≤
      1 / (n : ℝ) := by
  classical
  let W : Finset (Fin n) := timeEmbeddingWindows n 2 1
  let P : Finset (Fin p) := Finset.univ
  let S_main : Finset (Fin n × Fin p) := W ×ˢ P
  let S_bdry : Finset (Fin n × Fin p) := (Finset.univ \ W) ×ˢ P
  have hact : graphActiveVertices (multivariateSignalDigraph n I) 2 1 = S_main ∪ S_bdry := by
    rw [graphActiveVertices_multivariateSignalDigraph_eq_univ_of_forall_exists_adj n hI 2 1]
    ext ⟨t, s⟩
    simp only [S_main, S_bdry, P, Finset.mem_univ, Finset.mem_union, Finset.mem_product,
      Finset.mem_sdiff, and_true, true_and, true_iff]
    exact em (t ∈ W)
  have hdisj : Disjoint S_main S_bdry := by
    rw [Finset.disjoint_left]
    rintro ⟨t, s⟩ h1 h2
    rw [Finset.mem_product] at h1 h2
    exact (Finset.mem_sdiff.mp h2.1).2 h1.1
  have hW_card : #W = n - 1 := by
    simpa [W] using card_timeEmbeddingWindows (n := n) (m := 2) (L := 1) (by omega)
  have hP_card : #P = p := by simp [P]
  have hmain_card : #S_main = p * (n - 1) := by
    rw [Finset.card_product, hW_card, hP_card, mul_comm]
  have hbdry_card : #S_bdry ≤ p := by
    have hsdiff : #(Finset.univ \ W) = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ W), Finset.card_univ, Fintype.card_fin,
        hW_card]
      omega
    rw [Finset.card_product, hsdiff, hP_card, one_mul]
  let pat : Fin n × Fin p → Equiv.Perm (Fin 2) := fun q ↦
    ordinalPattern
      (graphEmbeddingVec (multivariateSignalDigraph n I) (replicateChannels p x) 2 1 q)
  let pat₀ : Fin n → Equiv.Perm (Fin 2) := fun t ↦ ordinalPattern (timeEmbeddingVec x 2 1 t)
  have hcnt :
      #(@Finset.filter (Fin n × Fin p) (fun q ↦ pat q = π) (Classical.decPred _) S_main) =
        p * #(@Finset.filter (Fin n) (fun t ↦ pat₀ t = π) (Classical.decPred _) W) := by
    have h1 : @Finset.filter (Fin n × Fin p) (fun q ↦ pat q = π) (Classical.decPred _) S_main =
        S_main.filter (fun q ↦ pat q = π) := Finset.filter_congr_decidable _ _ _
    have h2 : @Finset.filter (Fin n) (fun t ↦ pat₀ t = π) (Classical.decPred _) W =
        W.filter (fun t ↦ pat₀ t = π) := Finset.filter_congr_decidable _ _ _
    rw [h1, h2]
    have hprod_filt :
        S_main.filter (fun q ↦ pat q = π) = (W.filter (fun t ↦ pat₀ t = π)) ×ˢ P := by
      ext ⟨t, s⟩
      simp only [S_main, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨ht, hs⟩, hpat⟩
        have heq : pat (t, s) = pat₀ t :=
          ordinalPattern_graphEmbeddingVec_replicateChannels_two_one I x ht s
        exact ⟨⟨ht, heq ▸ hpat⟩, hs⟩
      · rintro ⟨⟨ht, hpat₀⟩, hs⟩
        have heq : pat (t, s) = pat₀ t :=
          ordinalPattern_graphEmbeddingVec_replicateChannels_two_one I x ht s
        exact ⟨⟨ht, hs⟩, heq.trans hpat₀⟩
    rw [hprod_filt, Finset.card_product, hP_card, mul_comm]
  have hbound := abs_patternFreq_union_sub_le (N₀ := n - 1) hdisj hp (by omega) hmain_card
    hW_card hbdry_card pat pat₀ π hcnt
  have hsub : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    ring
  rw [hact]
  rwa [hsub] at hbound

/-- **Proposition 1(5) (Asymptotic convergence $\mathrm{MPE}_G(\mathbf{U}) \approx
\mathrm{PE}(U_t)$)**: for $p \ge 1$, any sink-free channel-interaction digraph $I$ on `Fin p`,
and any family of univariate time series $x_n : \mathrm{Fin}\,n \to \mathbb{R}$, the graph-product
multivariate permutation entropy of the $p$-fold replicated signal at $(m, L) = (2, 1)$ converges
to $\mathrm{PE}(x_n, 2, 1)$ as $n \to \infty$. -/
theorem tendsto_abs_multivariatePermEntropy_replicateChannels_sub_zero {p : ℕ} (hp : 1 ≤ p)
    {I : Digraph (Fin p)} (hI : ∀ s : Fin p, ∃ s' : Fin p, I.Adj s s')
    (x : ∀ n : ℕ, Fin n → ℝ) :
    Filter.Tendsto
      (fun n ↦ |multivariatePermEntropy I (replicateChannels p (x n)) 2 1 -
        permutationEntropy (x n) 2 1|)
      Filter.atTop (nhds 0) := by
  let p_seq : ℕ → Equiv.Perm (Fin 2) → ℝ := fun n ↦
    patternFreq (graphActiveVertices (multivariateSignalDigraph n I) 2 1)
      (fun q ↦ ordinalPattern
        (graphEmbeddingVec (multivariateSignalDigraph n I) (replicateChannels p (x n)) 2 1 q))
  let q_seq : ℕ → Equiv.Perm (Fin 2) → ℝ := fun n ↦
    patternFreq (timeEmbeddingWindows n 2 1)
      (fun t ↦ ordinalPattern (timeEmbeddingVec (x n) 2 1 t))
  have hdiff : ∀ π : Equiv.Perm (Fin 2),
      Filter.Tendsto (fun n ↦ p_seq n π - q_seq n π) Filter.atTop (nhds 0) := by
    intro π
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero_norm' ?_ tendsto_one_div_atTop_nhds_zero_nat
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    simpa [Real.norm_eq_abs, p_seq, q_seq] using
      abs_patternFreq_replicateChannels_sub_le hn hp hI (x n) π
  simp only [multivariatePermEntropy_def, graphPermutationEntropy_def, permutationEntropy_def]
  exact tendsto_abs_normalizedPermEntropy_sub_zero
    (Filter.Eventually.of_forall fun n ↦ fun π ↦
      ⟨patternFreq_nonneg _ _ π, patternFreq_le_one _ _ π⟩)
    (Filter.Eventually.of_forall fun n ↦ fun π ↦
      ⟨patternFreq_nonneg _ _ π, patternFreq_le_one _ _ π⟩)
    hdiff

/-- **Proposition 1(5) (Default complete-channel asymptotic convergence)**: for any $p \ge 2$ and
any family of time series $x_n : \mathrm{Fin}\,n \to \mathbb{R}$,
$|\mathrm{MPE}_G^{\mathrm{default}}(\mathbf{U}_n, 2, 1) - \mathrm{PE}(x_n, 2, 1)| \to 0$ as
$n \to \infty$. -/
theorem tendsto_abs_multivariatePermEntropyDefault_replicateChannels_sub_zero {p : ℕ}
    (hp : 2 ≤ p) (x : ∀ n : ℕ, Fin n → ℝ) :
    Filter.Tendsto
      (fun n ↦ |multivariatePermEntropyDefault (replicateChannels p (x n)) 2 1 -
        permutationEntropy (x n) 2 1|)
      Filter.atTop (nhds 0) :=
  tendsto_abs_multivariatePermEntropy_replicateChannels_sub_zero (by omega)
    (forall_exists_adj_defaultChannelInteraction hp) x

end IdenticalChannelsAsymptotic

/-! ### 4. Section V-A: Discrete-time Hénon map trajectory and coupling-sensitivity benchmarks -/

section HenonAndCouplingBenchmarks

/-- One step of the discrete-time two-dimensional Hénon dynamical system
$(x_{t + 1}, y_{t + 1}) = (1 - a x_t^2 + y_t,\; b x_t)$. -/
def henonStep (a b : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (1 - a * z.1 ^ 2 + z.2, b * z.1)

/-- Definitional unfolding of `henonStep`. -/
lemma henonStep_def (a b : ℝ) (z : ℝ × ℝ) :
    henonStep a b z = (1 - a * z.1 ^ 2 + z.2, b * z.1) := rfl

/-- $t$-step orbit of the Hénon map starting from initial condition $(x_0, y_0)$. -/
def henonOrbit (a b x₀ y₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x₀, y₀)
  | t + 1 => henonStep a b (henonOrbit a b x₀ y₀ t)

@[simp]
theorem henonOrbit_zero (a b x₀ y₀ : ℝ) :
    henonOrbit a b x₀ y₀ 0 = (x₀, y₀) := rfl

@[simp]
theorem henonOrbit_succ (a b x₀ y₀ : ℝ) (t : ℕ) :
    henonOrbit a b x₀ y₀ (t + 1) = henonStep a b (henonOrbit a b x₀ y₀ t) := rfl

/-- Two-channel length-$n$ multivariate time series generated by the Hénon orbit
$\mathbf{U} = \{(x_t, y_t)\}_{t = 0}^{n - 1} : \mathrm{Fin}\,n \times \mathrm{Fin}\,2 \to
\mathbb{R}$. -/
def henonSignal (a b x₀ y₀ : ℝ) (n : ℕ) : Fin n × Fin 2 → ℝ :=
  fun q ↦ if q.2 = 0 then (henonOrbit a b x₀ y₀ q.1.val).1 else (henonOrbit a b x₀ y₀ q.1.val).2

/-- First-coordinate recurrence $x_{t + 1} = 1 - a x_t^2 + y_t$ along `henonSignal`. -/
theorem henonSignal_succ_zero (a b x₀ y₀ : ℝ) {n t : ℕ} (ht : t + 1 < n) :
    henonSignal a b x₀ y₀ n (⟨t + 1, ht⟩, 0) =
      1 - a * (henonSignal a b x₀ y₀ n (⟨t, by omega⟩, 0)) ^ 2 +
        henonSignal a b x₀ y₀ n (⟨t, by omega⟩, 1) := by
  simp [henonSignal, henonOrbit_succ, henonStep_def]

/-- Second-coordinate recurrence $y_{t + 1} = b x_t$ along `henonSignal`. -/
theorem henonSignal_succ_one (a b x₀ y₀ : ℝ) {n t : ℕ} (ht : t + 1 < n) :
    henonSignal a b x₀ y₀ n (⟨t + 1, ht⟩, 1) =
      b * henonSignal a b x₀ y₀ n (⟨t, by omega⟩, 0) := by
  simp [henonSignal, henonOrbit_succ, henonStep_def]

/-- For every embedding dimension $m \ge 2$, delay $L \in \mathbb{N}$, and trajectory length
$n \ge 1$, the default graph-product multivariate permutation entropy of `henonSignal` lies in
$[0, 1]$. -/
theorem henonSignal_permEntropy_mem_Icc (a b x₀ y₀ : ℝ) {n m L : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    multivariatePermEntropyDefault (henonSignal a b x₀ y₀ n) m L ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨multivariatePermEntropyDefault_nonneg _ m L,
    multivariatePermEntropyDefault_le_one _ hm hn (by omega)⟩

/-- **Non-vacuity and cross-channel coupling separation witness**: on a $3$-sample, $2$-channel
signal where each individual channel is strictly increasing ($x = (0, 1, 2)$, $y = (10, 11, 12)$)
so that univariate $\mathrm{PE}$ and block $\mathrm{MMPE}$ both vanish, cross-channel averaging on
$\vec{P}_3 \square K_2$ yields strictly positive $\mathrm{MPE}_G^{\mathrm{default}} > 0$. -/
theorem multivariatePermEntropyDefault_ne_block_witness :
    let U : Fin 3 × Fin 2 → ℝ := fun q ↦ (q.1.val : ℝ) + 10 * (q.2.val : ℝ)
    multivariateBlockPermEntropy U 2 1 = 0 ∧
      0 < multivariatePermEntropyDefault U 2 1 ∧
      multivariatePermEntropyDefault U 2 1 ≠ multivariateBlockPermEntropy U 2 1 := by
  intro U
  have hmmpe : multivariateBlockPermEntropy U 2 1 = 0 := by
    rw [multivariateBlockPermEntropy_def, mmpePatternFreq_def]
    refine normalizedPermEntropy_patternFreq_eq_zero_of_const _ _ 1 fun q hq ↦ ?_
    rcases q with ⟨t, s⟩
    have ht : t ∈ timeEmbeddingWindows 3 2 1 := (Finset.mem_product.mp hq).1
    refine ordinalPattern_eq_one_iff_monotone.mpr fun j₁ j₂ hj ↦ ?_
    rw [timeEmbeddingVec_of_mem_windows _ ht j₁, timeEmbeddingVec_of_mem_windows _ ht j₂]
    fin_cases j₁ <;> fin_cases j₂ <;> simp at hj ⊢
    have hcast : (t.val : ℝ) ≤ ((t.val + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
    simp only [U]
    linarith
  have hact : graphActiveVertices (multivariateSignalDefaultDigraph 3 2) 2 1 = Finset.univ :=
    graphActiveVertices_multivariateSignalDefaultDigraph_eq_univ 3 (by omega) 2 1
  have hS : (graphActiveVertices (multivariateSignalDefaultDigraph 3 2) 2 1).Nonempty := by
    rw [hact]
    exact ⟨(0, 0), Finset.mem_univ _⟩
  have hpat00 :
      ordinalPattern (graphEmbeddingVec (multivariateSignalDefaultDigraph 3 2) U 2 1 (0, 0)) =
        1 := by
    refine ordinalPattern_eq_one_iff_monotone.mpr fun j₁ j₂ hj ↦ ?_
    have hw1 :
        (multivariateSignalDefaultDigraph 3 2).walkOutFinset 1 (0, 0) = {(1, 0), (0, 1)} := by
      ext ⟨a, b⟩
      rw [Digraph.mem_walkOutFinset_iff, Digraph.walkOutSet_one, Digraph.mem_outNeighborSet_iff,
        multivariateSignalDefaultDigraph_adj]
      fin_cases a <;> fin_cases b <;> decide
    fin_cases j₁ <;> fin_cases j₂ <;>
      simp only [Fin.isValue, Fin.zero_eta, graphEmbeddingVec_apply, Fin.coe_ofNat_eq_mod,
        Nat.zero_mod, mul_one, graphWalkMean_zero, Fin.mk_one, Nat.mod_succ, ge_iff_le,
        le_refl] at hj ⊢
    all_goals try omega
    rw [graphWalkMean_def, hw1]
    norm_num [U]
  have hpat01 :
      ordinalPattern (graphEmbeddingVec (multivariateSignalDefaultDigraph 3 2) U 2 1 (0, 1)) =
        Fin.revPerm := by
    refine ordinalPattern_eq_revPerm_of_strictAnti fun j₁ j₂ hj ↦ ?_
    have hw1 :
        (multivariateSignalDefaultDigraph 3 2).walkOutFinset 1 (0, 1) = {(1, 1), (0, 0)} := by
      ext ⟨a, b⟩
      rw [Digraph.mem_walkOutFinset_iff, Digraph.walkOutSet_one, Digraph.mem_outNeighborSet_iff,
        multivariateSignalDefaultDigraph_adj]
      fin_cases a <;> fin_cases b <;> decide
    fin_cases j₁ <;> fin_cases j₂ <;>
      simp only [Fin.isValue, Fin.mk_one, graphEmbeddingVec_apply, Fin.coe_ofNat_eq_mod,
        Nat.mod_succ, mul_one, Fin.zero_eta, Nat.zero_mod, graphWalkMean_zero, gt_iff_lt,
        lt_self_iff_false] at hj ⊢
    all_goals try omega
    rw [graphWalkMean_def, hw1]
    norm_num [U]
  have hrev_ne : (Fin.revPerm : Equiv.Perm (Fin 2)) ≠ 1 := by
    intro h
    have h0 : (Fin.revPerm : Equiv.Perm (Fin 2)) 0 = (1 : Equiv.Perm (Fin 2)) 0 :=
      congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) h
    revert h0
    decide
  have hne0 : multivariatePermEntropyDefault U 2 1 ≠ 0 := by
    rw [multivariatePermEntropyDefault_def, multivariatePermEntropy_def,
      ← multivariateSignalDefaultDigraph_def, graphPermutationEntropy_def,
      ne_eq, normalizedPermEntropy_patternFreq_eq_zero_iff (by omega) hS]
    rintro ⟨π, hπ⟩
    have e00 := hπ (0, 0) (by rw [hact]; exact Finset.mem_univ _)
    have e01 := hπ (0, 1) (by rw [hact]; exact Finset.mem_univ _)
    rw [hpat00] at e00
    rw [hpat01] at e01
    exact hrev_ne (e01.trans e00.symm)
  have hpos : 0 < multivariatePermEntropyDefault U 2 1 :=
    lt_of_le_of_ne (multivariatePermEntropyDefault_nonneg U 2 1) hne0.symm
  refine ⟨hmmpe, hpos, ?_⟩
  rw [hmmpe]
  exact hne0

end HenonAndCouplingBenchmarks

end Papers.arxiv_2203_00550
