module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Liu, Yonglong Li, Pengfei Huang, Paul H.
   Siegel, "Rate-Constrained Shaping Codes for Finite-State Channels With Cost",
   arXiv:2205.03731 (v1), https://arxiv.org/abs/2205.03731v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.Probability.MarkovChain.Unichain
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2205_03731.Channel
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite-State Variable-Length Codes and Graph Equivalence (`arXiv:2205.03731v1`, Section III.A)

This module formalizes Section III.A of Liu–Li–Huang–Siegel (`arXiv:2205.03731v1`), defining
positive-probability finite i.i.d. sources (`IIDSource`, `wordPMF`, `uniformSource`), finite-state
variable-length prefix-free codes (`FSCode`), the strict Perron-root growth bound `1 < λ(0)` when
`|X|^q ≥ 2`, the encoding trajectory (`encodeStateSeq`, `encodeWordSeq`, `encodeCodewordSeq`), full
and closed irreducible state/codeword graphs and transition matrices, Lemma 1
(`state::lemma::graph_equivalence`, Equations (14)–(15)) together with the Markov path-law theorem
(`encodeCodewordSeq_hasLaw_markovChainLaw`), expected codeword length `𝔼[L]`, expected edge counts
`𝔼[N_e]`, expansion factor `f = 𝔼[L] / q`, Cesàro limit formulas (Equations (16)–(17)), and the
stationary edge-flow conservation law.

## Main declarations

- `IIDSource`, `wordPMF`, `wordPMF_pos`, `pmfEntropyBase_wordPMF`, `uniformSource`,
  `pmfEntropyBase_uniformSource`.
- `FSCode`, `exists_length_bounds`, `one_lt_perronRoot_of_fscode`.
- `encodeStateSeq`, `encodeWordSeq`, `encodeCodewordSeq`, `stateGraphFull`, `codewordGraphFull`,
  `stateTransitionFull`.
- `StateSub`, `stateGraph`, `IsClosedIrredStateSet`, `stateMatrix`, `stateStationaryDist`.
- `codewordGraph`, `codewordTransitionMatrix`, `codewordGraph_isIrreducible`,
  `codewordTransitionMatrix_isIrreducible`, `codewordTransitionMatrix_isStochasticMatrix`,
  `codewordTransitionMatrix_apply_eq`, `codewordStationaryDist`, `codewordStationaryDist_eq`,
  `encodeCodewordSeq_hasLaw_markovChainLaw`.
- `expectedCodewordLength`, `expectedEdgeCount`, `expansionFactor`,
  `tendsto_cesaro_expectedCodewordLength`, `tendsto_cesaro_expectedEdgeCount`,
  `sum_expectedEdgeCount_eq_expectedCodewordLength`, `expectedCodewordLength_ge_one`,
  `expectedEdgeCount_flowConservation`.

## Source correspondence

- `paper.tex:437-560`: Section III.A definitions, Fig. 2, Eq. (11),
  Lemma 1 (`state::lemma::graph_equivalence`, Eqs. (14)–(15)), and Eqs. (16)–(17).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_03731

open scoped BigOperators ENNReal Matrix Topology
open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

section SourceModel

/-- A finite-alphabet i.i.d. source with strictly positive letter probabilities. -/
@[ext]
structure IIDSource (X : Type*) [Fintype X] where
  /-- Single-letter probability mass function $P$ on alphabet `X`. -/
  pmf : PMF X
  /-- Every symbol has strictly positive probability $P(x) > 0$. -/
  pos_prob : ∀ x : X, 0 < pmf x

variable {X : Type*} [Fintype X]

lemma IIDSource.pmf_ne_zero (src : IIDSource X) (x : X) : src.pmf x ≠ 0 :=
  (src.pos_prob x).ne'

lemma IIDSource.toReal_pos (src : IIDSource X) (x : X) : 0 < (src.pmf x).toReal :=
  ENNReal.toReal_pos (src.pmf_ne_zero x) (src.pmf.apply_ne_top x)

lemma IIDSource.nonempty (src : IIDSource X) : Nonempty X := by
  obtain ⟨x, _⟩ := src.pmf.support_nonempty
  exact ⟨x⟩

/-- Product distribution $P(x^q) = \prod_{i=0}^{q-1} P(x_i)$ on length-`q` source words. -/
def wordPMF (src : IIDSource X) (q : ℕ) : PMF (Fin q → X) :=
  PMF.pi (fun _ : Fin q ↦ src.pmf)

lemma wordPMF_def (src : IIDSource X) (q : ℕ) :
    wordPMF src q = PMF.pi (fun _ : Fin q ↦ src.pmf) := by
  simp only [wordPMF]

@[simp]
lemma wordPMF_apply (src : IIDSource X) (q : ℕ) (w : Fin q → X) :
    wordPMF src q w = ∏ i : Fin q, src.pmf (w i) := by
  rw [wordPMF_def, PMF.pi_apply]

lemma wordPMF_pos (src : IIDSource X) (q : ℕ) (w : Fin q → X) :
    0 < wordPMF src q w :=
  pos_iff_ne_zero.mpr (PMF.pi_apply_ne_zero (fun _ x ↦ src.pmf_ne_zero x) w)

lemma wordPMF_toReal_pos (src : IIDSource X) (q : ℕ) (w : Fin q → X) :
    0 < (wordPMF src q w).toReal :=
  ENNReal.toReal_pos (wordPMF_pos src q w).ne' ((wordPMF src q).apply_ne_top w)

/-- The base-2 Shannon entropy of length-`q` i.i.d. blocks equals `q * H₂(X)`. -/
theorem pmfEntropyBase_wordPMF (src : IIDSource X) (q : ℕ) :
    InformationTheory.pmfEntropyBase 2 (wordPMF src q) =
      (q : ℝ) * InformationTheory.pmfEntropyBase 2 src.pmf := by
  rw [wordPMF_def, InformationTheory.pmfEntropyBase_pi_const]

end SourceModel

section UniformSource

/-- Uniform i.i.d. source over a finite nonempty alphabet `X`. -/
def uniformSource (X : Type*) [Fintype X] [Nonempty X] : IIDSource X where
  pmf := PMF.uniformFintype X
  pos_prob x := by simp [ENNReal.natCast_ne_top]

@[simp]
lemma uniformSource_pmf (X : Type*) [Fintype X] [Nonempty X] :
    (uniformSource X).pmf = PMF.uniformFintype X := by
  simp only [uniformSource]

/-- The base-2 Shannon entropy of a uniform source over `X` equals `log₂ |X|`. -/
theorem pmfEntropyBase_uniformSource (X : Type*) [Fintype X] [Nonempty X] :
    InformationTheory.pmfEntropyBase 2 (uniformSource X).pmf =
      Real.logb 2 (Fintype.card X) := by
  rw [uniformSource_pmf, InformationTheory.pmfEntropyBase_def, Real.logb]
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hterm (x : X) :
      Real.negMulLog (((PMF.uniformFintype X) x).toReal) =
        (Fintype.card X : ℝ)⁻¹ * Real.log (Fintype.card X) := by
    rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Real.negMulLog_def]
    dsimp only
    rw [Real.log_inv]
    ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hcard, one_mul, Nat.cast_ofNat]

end UniformSource

section FSCodeDefs

/-- A finite-state variable-length code $\phi : \mathcal{V} \times \mathcal{X}^q \to \mathcal{E}^*$
on a costly channel `ch`, mapping each state-word pair `(v, w)` to a nonempty directed walk in
`ch.graph` starting at `v` and ending at `endState v w`, with each subcodebook prefix-free. -/
structure FSCode {V : Type*} [Fintype V] (ch : CostlyChannel V) (X : Type*) (q : ℕ) where
  /-- Ending state $G(v, w) = \mathrm{end}(\phi(v, w))$. -/
  endState : V → (Fin q → X) → V
  /-- Directed walk in `ch.graph` representing $\phi(v, w)$. -/
  codewalk : ∀ v w, ArrowWalk ch.graph.AdjHom v (endState v w)
  /-- Every codeword walk has positive length `1 ≤ L(φ(v, w))`. -/
  pos_length : ∀ v w, 1 ≤ (codewalk v w).length
  /-- Each state-dependent subcodebook $\mathcal{Y}_v$ is an injective prefix-free code. -/
  prefix_free : ∀ v, InformationTheory.IsPrefixFreeCode (fun w ↦ walkEdges ch (codewalk v w))
  /-- Fixed initial encoder state $v_0 \in \mathcal{V}$. -/
  startState : V

variable {V : Type*} [Fintype V] {ch : CostlyChannel V} {X : Type*} {q : ℕ}

/-- Every finite-state code on a finite alphabet admits uniform positive length bounds
`0 < l` and `l ≤ (φ.codewalk v w).length < L`. -/
theorem exists_length_bounds [Finite X] (φ : FSCode ch X q) :
    ∃ l L : ℕ, 0 < l ∧
      ∀ (v : V) (w : Fin q → X), l ≤ (φ.codewalk v w).length ∧ (φ.codewalk v w).length < L := by
  let _ : Fintype X := Fintype.ofFinite X
  refine ⟨1, 1 + Finset.univ.sup (fun p : V × (Fin q → X) ↦ (φ.codewalk p.1 p.2).length),
    Nat.one_pos, fun v w ↦ ⟨φ.pos_length v w, ?_⟩⟩
  exact Nat.lt_one_add_iff.mpr
    (Finset.le_sup (f := fun p : V × (Fin q → X) ↦ (φ.codewalk p.1 p.2).length)
      (Finset.mem_univ (v, w)))

private lemma walkEdges_eq_ofFn_of_unique_adj {f : V → V}
    (hf : ∀ u v : V, ch.graph.Adj u v → v = f u) :
    ∀ {s t : V} (p : ArrowWalk ch.graph.AdjHom s t),
      t = f^[p.length] s ∧
        walkEdges ch p = List.ofFn (fun i : Fin p.length ↦ (f^[i.1] s, f^[i.1 + 1] s)) := by
  let _ : Quiver V := ⟨ch.graph.AdjHom⟩
  intro s t p
  induction p with
  | nil => simp
  | @cons x t' q e ih =>
    rcases ih with ⟨hx, hwalk⟩
    have ht' : t' = f x := hf x t' e.down
    have hlen : ArrowWalk.length (q.cons e) = ArrowWalk.length q + 1 := rfl
    refine ⟨?_, ?_⟩
    · rw [hlen, Function.iterate_succ_apply', ht']
      exact congrArg f hx
    · rw [walkEdges_cons, hwalk, hlen, List.ofFn_succ']
      simp [hx, ht', Function.iterate_succ_apply']

private lemma isPrefix_ofFn_of_le {α : Type*} (g : ℕ → α) {n m : ℕ} (hnm : n ≤ m) :
    (List.ofFn fun i : Fin n ↦ g i.1) <+: List.ofFn fun i : Fin m ↦ g i.1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  clear hnm
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, List.ofFn_succ', List.concat_eq_append]
    exact ih.trans (List.prefix_append _ _)

/-- Whenever `2 ≤ |X|` and `1 ≤ q`, any channel supporting an `FSCode` satisfies `1 < λ(0)`
(the Perron root of the channel adjacency matrix is strictly greater than `1`). -/
theorem one_lt_perronRoot_of_fscode [Fintype X] (φ : FSCode ch X q)
    (hX : 2 ≤ Fintype.card X) (hq : 1 ≤ q) :
    1 < Matrix.perronRoot (ch.graph.adjMatrix ℝ) := by
  classical
  let A : Matrix V V ℝ := ch.graph.adjMatrix ℝ
  have : Nonempty V := ⟨φ.startState⟩
  have hrow : ∀ u : V, 1 ≤ ∑ v : V, A u v := fun u ↦ by
    obtain ⟨p, hp⟩ := ch.irreducible.connected u u
    let _ : Quiver V := A.toQuiver
    obtain ⟨v, p₁, _, _, hp₁⟩ := p.exists_eq_comp_of_le_length (n := 1) hp
    obtain ⟨c, p', e, rfl⟩ := (Quiver.Path.length_ne_zero_iff_eq_cons (p := p₁)).1 (by omega)
    obtain rfl : u = c := Quiver.Path.eq_of_length_zero p' (by simp_all)
    have hadj : ch.graph.Adj u v := by
      by_contra hnot
      have h0 : A u v = 0 := Digraph.adjMatrix_apply_of_not_adj hnot
      linarith [e.down]
    have h1 : A u v = 1 := Digraph.adjMatrix_apply_of_adj hadj
    exact h1 ▸ Finset.single_le_sum (fun j _ ↦ ch.irreducible.nonneg u j) (Finset.mem_univ v)
  have hge1 : 1 ≤ Matrix.perronRoot A :=
    Matrix.le_perronRoot_of_le_rowSum ch.irreducible.nonneg zero_le_one hrow
  refine lt_of_le_of_ne hge1 fun heq ↦ ?_
  obtain ⟨r, hr, u, hu, hAu⟩ := ch.irreducible.exists_mulVec_eq_smul
  have hr1 : r = 1 := by
    have := Matrix.perronRoot_eq_of_isIrreducible_mulVec ch.irreducible hr.le hu hAu
    linarith
  rw [hr1, one_smul] at hAu
  have h01 : ∀ i j : V, A i j = 0 ∨ 1 ≤ A i j := fun i j ↦ by
    by_cases hij : ch.graph.Adj i j
    · right; exact (Digraph.adjMatrix_apply_of_adj hij).ge
    · left; exact Digraph.adjMatrix_apply_of_not_adj hij
  have hperm := Matrix.isPermutationMatrix_of_isIrreducible_of_pos_eigenvector
    ch.irreducible h01 hu hAu
  obtain ⟨huniq, _⟩ := (Matrix.isPermutationMatrix_iff_unique_one A).mp hperm
  choose f hf1 hf0 using huniq
  have hadj_eq : ∀ u v : V, ch.graph.Adj u v → v = f u := fun u v huv ↦ by
    by_contra hne
    have h1 : A u v = 1 := Digraph.adjMatrix_apply_of_adj huv
    have h0 : A u v = 0 := hf0 u v hne
    linarith
  have hcard_words : 2 ≤ Fintype.card (Fin q → X) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    have hpow : 2 ^ 1 ≤ (Fintype.card X) ^ q :=
      Nat.pow_le_pow_iff_left (by omega) |>.mpr hX |>.trans
        (Nat.pow_le_pow_right (by omega) hq)
    simpa using hpow
  have : Nontrivial (Fin q → X) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w₁, w₂, hne⟩ := exists_pair_ne (Fin q → X)
  have hpref_pair : ∀ a b : Fin q → X,
      (φ.codewalk φ.startState a).length ≤ (φ.codewalk φ.startState b).length → a = b := by
    intro a b hle
    have h1 := (walkEdges_eq_ofFn_of_unique_adj hadj_eq (φ.codewalk φ.startState a)).2
    have h2 := (walkEdges_eq_ofFn_of_unique_adj hadj_eq (φ.codewalk φ.startState b)).2
    have hp : walkEdges ch (φ.codewalk φ.startState a) <+:
        walkEdges ch (φ.codewalk φ.startState b) := by
      rw [h1, h2]
      exact isPrefix_ofFn_of_le (fun k ↦ (f^[k] φ.startState, f^[k + 1] φ.startState)) hle
    exact (InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp
      (φ.prefix_free φ.startState)) a b hp
  rcases le_total (φ.codewalk φ.startState w₁).length
      (φ.codewalk φ.startState w₂).length with hle | hle
  · exact hne (hpref_pair w₁ w₂ hle)
  · exact hne.symm (hpref_pair w₂ w₁ hle)

end FSCodeDefs

section EncodingAndFullGraphs

variable {V : Type*} [Fintype V] {ch : CostlyChannel V} {X : Type*} {q : ℕ}

/-- State trajectory `v₀, v₁, ...` generated by encoding `xs : ℕ → (Fin q → X)` with `φ`. -/
def encodeStateSeq (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) : ℕ → V
  | 0 => φ.startState
  | n + 1 => φ.endState (encodeStateSeq φ xs n) (xs n)

@[simp]
lemma encodeStateSeq_zero (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) :
    encodeStateSeq φ xs 0 = φ.startState := by
  simp only [encodeStateSeq]

@[simp]
lemma encodeStateSeq_succ (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) (n : ℕ) :
    encodeStateSeq φ xs (n + 1) = φ.endState (encodeStateSeq φ xs n) (xs n) := by
  simp only [encodeStateSeq]

/-- Emitted channel edge-sequence codeword `y_{n+1} = φ(v_n, x_{n+1})` at step `n`. -/
def encodeWordSeq (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) (n : ℕ) : List (V × V) :=
  walkEdges ch (φ.codewalk (encodeStateSeq φ xs n) (xs n))

lemma encodeWordSeq_def (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) (n : ℕ) :
    encodeWordSeq φ xs n = walkEdges ch (φ.codewalk (encodeStateSeq φ xs n) (xs n)) := by
  simp only [encodeWordSeq]

/-- Codeword-graph state sequence `(v_n, x_{n+1})` in `V × (Fin q → X)` at step `n`. -/
def encodeCodewordSeq (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) (n : ℕ) :
    V × (Fin q → X) :=
  (encodeStateSeq φ xs n, xs n)

lemma encodeCodewordSeq_def (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) (n : ℕ) :
    encodeCodewordSeq φ xs n = (encodeStateSeq φ xs n, xs n) := by
  simp only [encodeCodewordSeq]

@[simp]
lemma encodeCodewordSeq_fst (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) (n : ℕ) :
    (encodeCodewordSeq φ xs n).1 = encodeStateSeq φ xs n := by
  simp only [encodeCodewordSeq]

@[simp]
lemma encodeCodewordSeq_snd (φ : FSCode ch X q) (xs : ℕ → (Fin q → X)) (n : ℕ) :
    (encodeCodewordSeq φ xs n).2 = xs n := by
  simp only [encodeCodewordSeq]

/-- Full state graph $\mathcal{G}_0$ on `V` (`paper.tex:496`). -/
def stateGraphFull (φ : FSCode ch X q) : Digraph V where
  Adj u v := ∃ w : Fin q → X, φ.endState u w = v

@[simp]
lemma stateGraphFull_adj (φ : FSCode ch X q) (u v : V) :
    (stateGraphFull φ).Adj u v ↔ ∃ w : Fin q → X, φ.endState u w = v := Iff.rfl

/-- Full codeword graph $\mathcal{F}_0$ on `V × (Fin q → X)` (`paper.tex:491`). -/
def codewordGraphFull (φ : FSCode ch X q) : Digraph (V × (Fin q → X)) where
  Adj p₁ p₂ := φ.endState p₁.1 p₁.2 = p₂.1

@[simp]
lemma codewordGraphFull_adj (φ : FSCode ch X q) (p₁ p₂ : V × (Fin q → X)) :
    (codewordGraphFull φ).Adj p₁ p₂ ↔ φ.endState p₁.1 p₁.2 = p₂.1 := Iff.rfl

/-- Full state transition matrix $t^{G_0}_{ij} = \sum_{w : G(v_i, w) = v_j} P(w)$. -/
def stateTransitionFull [Fintype X] (φ : FSCode ch X q) (src : IIDSource X) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun u v ↦
    ∑ w : Fin q → X, if φ.endState u w = v then (wordPMF src q w).toReal else 0

lemma stateTransitionFull_def [Fintype X] [DecidableEq V] (φ : FSCode ch X q)
    (src : IIDSource X) :
    stateTransitionFull φ src =
      Matrix.of fun u v ↦
        ∑ w : Fin q → X, if φ.endState u w = v then (wordPMF src q w).toReal else 0 := by
  classical ext u v; simp only [stateTransitionFull, Matrix.of_apply]; congr!

@[simp]
lemma stateTransitionFull_apply [Fintype X] [DecidableEq V] (φ : FSCode ch X q)
    (src : IIDSource X) (u v : V) :
    stateTransitionFull φ src u v =
      ∑ w : Fin q → X, if φ.endState u w = v then (wordPMF src q w).toReal else 0 := by
  rw [stateTransitionFull_def, Matrix.of_apply]

lemma stateTransitionFull_nonneg [Fintype X] (φ : FSCode ch X q) (src : IIDSource X) (u v : V) :
    0 ≤ stateTransitionFull φ src u v := by
  classical
  rw [stateTransitionFull_apply]
  refine Finset.sum_nonneg fun w _ ↦ ?_
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

lemma stateTransitionFull_isStochasticMatrix [Fintype X] (φ : FSCode ch X q)
    (src : IIDSource X) : IsStochasticMatrix (stateTransitionFull φ src) := by
  classical
  refine ⟨stateTransitionFull_nonneg φ src, fun u ↦ ?_⟩
  simp_rw [stateTransitionFull_apply]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact PMF.sum_toReal_eq_one (wordPMF src q)

lemma stateTransitionFull_pos_iff [Fintype X] (φ : FSCode ch X q) (src : IIDSource X)
    (u v : V) : 0 < stateTransitionFull φ src u v ↔ (stateGraphFull φ).Adj u v := by
  classical
  rw [stateTransitionFull_apply, stateGraphFull_adj]
  have hnn : ∀ w ∈ (Finset.univ : Finset (Fin q → X)),
      0 ≤ if φ.endState u w = v then (wordPMF src q w).toReal else 0 := fun w _ ↦ by
    split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  rw [Finset.sum_pos_iff_of_nonneg hnn]
  constructor
  · rintro ⟨w, _, hw⟩
    by_cases heq : φ.endState u w = v
    · exact ⟨w, heq⟩
    · simp [heq] at hw
  · rintro ⟨w, hw⟩
    refine ⟨w, Finset.mem_univ w, ?_⟩
    simp only [hw, ↓reduceIte]
    exact wordPMF_toReal_pos src q w

end EncodingAndFullGraphs

section ClosedIrreducibleStateComponent

variable {V : Type*} [Fintype V] {ch : CostlyChannel V} {X : Type*} {q : ℕ}

/-- Vertex subtype of a closed irreducible state subset `VG ⊆ V`. -/
abbrev StateSub (VG : Finset V) : Type _ := {v : V // v ∈ VG}

private lemma sum_stateSub_eq_univ (VG : Finset V) (f : V → ℝ) (hf : ∀ v ∉ VG, f v = 0) :
    ∑ u : StateSub VG, f u.1 = ∑ v : V, f v := by
  classical
  have h1 : (∑ u : StateSub VG, f u.1) = ∑ v ∈ VG, f v :=
    Finset.sum_bij (fun u _ ↦ u.1) (fun u _ ↦ u.2) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [h1]
  exact Finset.sum_subset (Finset.subset_univ VG) fun v _ hv ↦ hf v hv

/-- Induced state graph $\mathcal{G}$ on `StateSub VG`. -/
def stateGraph (φ : FSCode ch X q) (VG : Finset V) : Digraph (StateSub VG) where
  Adj u v := ∃ w : Fin q → X, φ.endState u.1 w = v.1

@[simp]
lemma stateGraph_adj (φ : FSCode ch X q) (VG : Finset V) (u v : StateSub VG) :
    (stateGraph φ VG).Adj u v ↔ ∃ w : Fin q → X, φ.endState u.1 w = v.1 := Iff.rfl

lemma stateGraph_adjMatrix_eq_submatrix (φ : FSCode ch X q) (VG : Finset V) :
    (stateGraph φ VG).adjMatrix ℝ =
      ((stateGraphFull φ).adjMatrix ℝ).submatrix (Subtype.val : StateSub VG → V) Subtype.val := by
  classical
  ext u v
  simp [Digraph.adjMatrix_apply, Matrix.submatrix_apply]

/-- Predicate that `VG` is a closed irreducible state component of `φ` containing `φ.startState`
(`paper.tex:503`). -/
def IsClosedIrredStateSet (φ : FSCode ch X q) (VG : Finset V) : Prop :=
  φ.startState ∈ VG ∧ (∀ v ∈ VG, ∀ w : Fin q → X, φ.endState v w ∈ VG) ∧
    ((stateGraph φ VG).adjMatrix ℝ).IsIrreducible

lemma isClosedIrredStateSet_def (φ : FSCode ch X q) (VG : Finset V) :
    IsClosedIrredStateSet φ VG ↔
      φ.startState ∈ VG ∧ (∀ v ∈ VG, ∀ w : Fin q → X, φ.endState v w ∈ VG) ∧
        ((stateGraph φ VG).adjMatrix ℝ).IsIrreducible := Iff.rfl

lemma IsClosedIrredStateSet.startState_mem {φ : FSCode ch X q} {VG : Finset V}
    (h : IsClosedIrredStateSet φ VG) : φ.startState ∈ VG := h.1

lemma IsClosedIrredStateSet.endState_mem {φ : FSCode ch X q} {VG : Finset V}
    (h : IsClosedIrredStateSet φ VG) {v : V} (hv : v ∈ VG) (w : Fin q → X) :
    φ.endState v w ∈ VG := h.2.1 v hv w

lemma IsClosedIrredStateSet.graph_isIrreducible {φ : FSCode ch X q} {VG : Finset V}
    (h : IsClosedIrredStateSet φ VG) : ((stateGraph φ VG).adjMatrix ℝ).IsIrreducible := h.2.2

lemma IsClosedIrredStateSet.nonempty_stateSub {φ : FSCode ch X q} {VG : Finset V}
    (h : IsClosedIrredStateSet φ VG) : Nonempty (StateSub VG) :=
  ⟨⟨φ.startState, h.startState_mem⟩⟩

lemma encodeStateSeq_mem_of_isClosedIrred {φ : FSCode ch X q} {VG : Finset V}
    (hVG : IsClosedIrredStateSet φ VG) (xs : ℕ → (Fin q → X)) :
    ∀ n : ℕ, encodeStateSeq φ xs n ∈ VG
  | 0 => hVG.startState_mem
  | n + 1 => hVG.endState_mem (encodeStateSeq_mem_of_isClosedIrred hVG xs n) (xs n)

/-- Restricted state transition matrix $t^G_{ij}$ on `StateSub VG` (`paper.tex:506`, Eq. (11)). -/
def stateMatrix [Fintype X] (φ : FSCode ch X q) (src : IIDSource X) (VG : Finset V) :
    Matrix (StateSub VG) (StateSub VG) ℝ :=
  (stateTransitionFull φ src).submatrix Subtype.val Subtype.val

lemma stateMatrix_def [Fintype X] (φ : FSCode ch X q) (src : IIDSource X) (VG : Finset V) :
    stateMatrix φ src VG = (stateTransitionFull φ src).submatrix Subtype.val Subtype.val := by
  simp only [stateMatrix]

@[simp]
lemma stateMatrix_apply [Fintype X] [DecidableEq V] (φ : FSCode ch X q) (src : IIDSource X)
    (VG : Finset V) (u v : StateSub VG) :
    stateMatrix φ src VG u v =
      ∑ w : Fin q → X, if φ.endState u.1 w = v.1 then (wordPMF src q w).toReal else 0 := by
  rw [stateMatrix_def, Matrix.submatrix_apply, stateTransitionFull_apply]

lemma stateMatrix_nonneg [Fintype X] (φ : FSCode ch X q) (src : IIDSource X) (VG : Finset V)
    (u v : StateSub VG) : 0 ≤ stateMatrix φ src VG u v :=
  stateTransitionFull_nonneg φ src u.1 v.1

lemma stateMatrix_pos_iff [Fintype X] (φ : FSCode ch X q) (src : IIDSource X) (VG : Finset V)
    (u v : StateSub VG) : 0 < stateMatrix φ src VG u v ↔ (stateGraph φ VG).Adj u v := by
  rw [stateMatrix_def, Matrix.submatrix_apply, stateTransitionFull_pos_iff]
  rfl

private lemma isIrreducible_iff_of_pos_iff {ι : Type*} {A B : Matrix ι ι ℝ}
    (hAnn : ∀ i j, 0 ≤ A i j) (hBnn : ∀ i j, 0 ≤ B i j)
    (hpos : ∀ i j, 0 < A i j ↔ 0 < B i j) : A.IsIrreducible ↔ B.IsIrreducible := by
  have map_conn {M N : Matrix ι ι ℝ} (hM : M.IsIrreducible) (hNnn : ∀ i j, 0 ≤ N i j)
      (hMN : ∀ i j, 0 < M i j → 0 < N i j) : N.IsIrreducible := by
    refine ⟨hNnn, fun i j ↦ ?_⟩
    obtain ⟨p, hp⟩ := hM.connected i j
    let φ : @Prefunctor ι M.toQuiver ι N.toQuiver :=
      @Prefunctor.mk ι M.toQuiver ι N.toQuiver id fun {a b} e ↦ PLift.up (hMN a b e.down)
    refine ⟨@Prefunctor.mapPath ι M.toQuiver ι N.toQuiver φ i j p, ?_⟩
    rw [@Prefunctor.length_mapPath ι ι M.toQuiver N.toQuiver φ i j p]
    exact hp
  exact ⟨fun h ↦ map_conn h hBnn fun i j ↦ (hpos i j).mp,
    fun h ↦ map_conn h hAnn fun i j ↦ (hpos i j).mpr⟩

/-- Because every source word has positive probability, irreducibility of `stateMatrix` is
equivalent to irreducibility of the state subgraph `stateGraph φ VG`. -/
theorem stateMatrix_isIrreducible_iff [Fintype X] (φ : FSCode ch X q) (src : IIDSource X)
    (VG : Finset V) :
    (stateMatrix φ src VG).IsIrreducible ↔ ((stateGraph φ VG).adjMatrix ℝ).IsIrreducible := by
  classical
  refine isIrreducible_iff_of_pos_iff (stateMatrix_nonneg φ src VG) (fun i j ↦ by
    simp only [Digraph.adjMatrix_apply]; split_ifs <;> norm_num) fun i j ↦ ?_
  rw [stateMatrix_pos_iff, Digraph.adjMatrix_apply]
  split_ifs with h
  · exact iff_of_true h zero_lt_one
  · exact iff_of_false h (lt_irrefl 0)

theorem isClosedIrredStateSet_iff_stateMatrix [Fintype X] (φ : FSCode ch X q)
    (src : IIDSource X) (VG : Finset V) :
    IsClosedIrredStateSet φ VG ↔
      φ.startState ∈ VG ∧ (∀ v ∈ VG, ∀ w : Fin q → X, φ.endState v w ∈ VG) ∧
        (stateMatrix φ src VG).IsIrreducible := by
  rw [isClosedIrredStateSet_def, stateMatrix_isIrreducible_iff]

lemma stateMatrix_isStochasticMatrix [Fintype X] (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    IsStochasticMatrix (stateMatrix φ src VG) := by
  classical
  refine ⟨stateMatrix_nonneg φ src VG, fun u ↦ ?_⟩
  simp_rw [stateMatrix_apply]
  rw [Finset.sum_comm]
  have hinner (w : Fin q → X) :
      (∑ v : StateSub VG, if φ.endState u.1 w = v.1 then (wordPMF src q w).toReal else 0) =
        (wordPMF src q w).toReal := by
    let v₀ : StateSub VG := ⟨φ.endState u.1 w, hVG.endState_mem u.2 w⟩
    rw [Finset.sum_eq_single v₀]
    · simp [v₀]
    · intro v _ hne
      have hne1 : φ.endState u.1 w ≠ v.1 := fun h ↦ hne (Subtype.ext h.symm)
      simp [hne1]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  simp_rw [hinner]
  exact PMF.sum_toReal_eq_one (wordPMF src q)

lemma stateMatrix_isIrreducible [Fintype X] (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    (stateMatrix φ src VG).IsIrreducible :=
  (stateMatrix_isIrreducible_iff φ src VG).mpr hVG.graph_isIrreducible

lemma stateMatrix_isUnichain [Fintype X] [DecidableEq V] (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    (stateMatrix φ src VG).IsUnichain := by
  have : Nonempty (StateSub VG) := hVG.nonempty_stateSub
  exact (stateMatrix_isIrreducible φ src hVG).isUnichain
    (stateMatrix_isStochasticMatrix φ src hVG)

/-- Unique stationary state distribution $\pi_G : V \to \mathbb{R}$, supported on `VG` with
`π_G(v) > 0` for `v ∈ VG` (`paper.tex:509`). -/
def stateStationaryDist [Fintype X] (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (v : V) : ℝ := by
  classical
  exact if hv : v ∈ VG then (stateMatrix_isUnichain φ src hVG).stationary ⟨v, hv⟩ else 0

lemma stateStationaryDist_nonneg [Fintype X] (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (v : V) :
    0 ≤ stateStationaryDist φ src hVG v := by
  classical
  rw [stateStationaryDist]
  split_ifs with hv
  · exact (stateMatrix_isUnichain φ src hVG).isProbDist_stationary.nonneg ⟨v, hv⟩
  · exact le_rfl

lemma stateStationaryDist_eq_zero_of_notMem [Fintype X] (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) {v : V} (hv : v ∉ VG) :
    stateStationaryDist φ src hVG v = 0 := by
  classical simp [stateStationaryDist, hv]

lemma stateStationaryDist_pos_of_mem [Fintype X] (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) {v : V} (hv : v ∈ VG) :
    0 < stateStationaryDist φ src hVG v := by
  classical
  simp only [stateStationaryDist, hv, ↓reduceDIte]
  have : Nonempty (StateSub VG) := hVG.nonempty_stateSub
  let hU := stateMatrix_isUnichain φ src hVG
  rw [hU.stationary_pos_iff_mem_uniqueClosedClass,
    (stateMatrix_isIrreducible φ src hVG).uniqueClosedClass_eq_univ hU]
  trivial

lemma stateStationaryDist_pos_iff [Fintype X] (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (v : V) :
    0 < stateStationaryDist φ src hVG v ↔ v ∈ VG :=
  ⟨fun hpos ↦ by
    by_contra hnot
    linarith [stateStationaryDist_eq_zero_of_notMem φ src hVG hnot],
   stateStationaryDist_pos_of_mem φ src hVG⟩

lemma stateStationaryDist_isProbDist [Fintype X] (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    IsProbDist (stateStationaryDist φ src hVG) := by
  classical
  refine isProbDist_iff.mpr ⟨stateStationaryDist_nonneg φ src hVG, ?_⟩
  rw [← sum_stateSub_eq_univ VG _ (fun v hv ↦ stateStationaryDist_eq_zero_of_notMem φ src hVG hv)]
  have hcongr : (∑ v : StateSub VG, stateStationaryDist φ src hVG v.1) =
      ∑ v : StateSub VG, (stateMatrix_isUnichain φ src hVG).stationary v :=
    Finset.sum_congr rfl fun v _ ↦ by simp [stateStationaryDist, v.2]
  rw [hcongr, (stateMatrix_isUnichain φ src hVG).isProbDist_stationary.sum_eq_one]

lemma stateStationaryDist_isStationary_sub [Fintype X] (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    IsStationaryMeasure (stateMatrix φ src VG)
      (fun u : StateSub VG ↦ stateStationaryDist φ src hVG u.1) := by
  classical
  have heq : (fun u : StateSub VG ↦ stateStationaryDist φ src hVG u.1) =
      (stateMatrix_isUnichain φ src hVG).stationary := by
    ext u; simp [stateStationaryDist, u.2]
  rw [heq]
  exact (stateMatrix_isUnichain φ src hVG).isStationaryMeasure_stationary

lemma stateStationaryDist_isStationary [Fintype X] (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    IsStationaryMeasure (stateTransitionFull φ src) (stateStationaryDist φ src hVG) := by
  classical
  rw [isStationaryMeasure_iff]
  ext v
  simp only [Matrix.vecMul, dotProduct]
  rw [← sum_stateSub_eq_univ VG _ (fun u hu ↦ by
    rw [stateStationaryDist_eq_zero_of_notMem φ src hVG hu, zero_mul])]
  by_cases hv : v ∈ VG
  · have hstat := congrFun (stateStationaryDist_isStationary_sub φ src hVG) ⟨v, hv⟩
    simpa [Matrix.vecMul, dotProduct, stateMatrix_def] using hstat
  · rw [stateStationaryDist_eq_zero_of_notMem φ src hVG hv]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have h0 : stateTransitionFull φ src u.1 v = 0 := by
      rw [stateTransitionFull_apply]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      have hne : φ.endState u.1 w ≠ v := fun heq ↦ hv (heq ▸ hVG.endState_mem u.2 w)
      simp [hne]
    rw [h0, mul_zero]

lemma stateStationaryDist_sub_eq_stationary [Fintype X] [DecidableEq V] (φ : FSCode ch X q)
    (src : IIDSource X) {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    (fun u : StateSub VG ↦ stateStationaryDist φ src hVG u.1) =
      (stateMatrix_isUnichain φ src hVG).stationary := by
  refine (stateMatrix_isUnichain φ src hVG).eq_stationary ?_
    (stateStationaryDist_isStationary_sub φ src hVG)
  refine isProbDist_iff.mpr ⟨fun u ↦ stateStationaryDist_nonneg φ src hVG u.1, ?_⟩
  rw [sum_stateSub_eq_univ VG _ (fun u hu ↦ stateStationaryDist_eq_zero_of_notMem φ src hVG hu),
    (stateStationaryDist_isProbDist φ src hVG).sum_eq_one]

end ClosedIrreducibleStateComponent

section CodewordGraphLemma1

variable {V : Type*} [Fintype V] {ch : CostlyChannel V} {X : Type*} {q : ℕ}

/-- Codeword subgraph $\mathcal{F} \subseteq \mathcal{F}_0$ on `StateSub VG × (Fin q → X)`
(`paper.tex:513-521`). -/
def codewordGraph (φ : FSCode ch X q) (VG : Finset V) :
    Digraph (StateSub VG × (Fin q → X)) where
  Adj p₁ p₂ := φ.endState p₁.1.1 p₁.2 = p₂.1.1

@[simp]
lemma codewordGraph_adj (φ : FSCode ch X q) (VG : Finset V) (p₁ p₂ : StateSub VG × (Fin q → X)) :
    (codewordGraph φ VG).Adj p₁ p₂ ↔ φ.endState p₁.1.1 p₁.2 = p₂.1.1 := Iff.rfl

/-- Transition matrix $T^F$ on `StateSub VG × (Fin q → X)` (`paper.tex:531`, Eq. (14)). -/
def codewordTransitionMatrix [Fintype X] (φ : FSCode ch X q) (src : IIDSource X)
    (VG : Finset V) :
    Matrix (StateSub VG × (Fin q → X)) (StateSub VG × (Fin q → X)) ℝ := by
  classical
  exact Matrix.of fun p₁ p₂ ↦
    if φ.endState p₁.1.1 p₁.2 = p₂.1.1 then (wordPMF src q p₂.2).toReal else 0

lemma codewordTransitionMatrix_def [Fintype X] [DecidableEq V] (φ : FSCode ch X q)
    (src : IIDSource X) (VG : Finset V) :
    codewordTransitionMatrix φ src VG =
      Matrix.of fun p₁ p₂ ↦
        if φ.endState p₁.1.1 p₁.2 = p₂.1.1 then (wordPMF src q p₂.2).toReal else 0 := by
  classical ext p₁ p₂; simp only [codewordTransitionMatrix, Matrix.of_apply]; congr!

@[simp]
lemma codewordTransitionMatrix_apply [Fintype X] [DecidableEq V] (φ : FSCode ch X q)
    (src : IIDSource X) (VG : Finset V) (p₁ p₂ : StateSub VG × (Fin q → X)) :
    codewordTransitionMatrix φ src VG p₁ p₂ =
      if φ.endState p₁.1.1 p₁.2 = p₂.1.1 then (wordPMF src q p₂.2).toReal else 0 := by
  rw [codewordTransitionMatrix_def, Matrix.of_apply]

/-- **Eq. (14)** (`paper.tex:531`): along an edge `(y_{i,j}, y_{k,l})` of $\mathcal{F}$, the
transition probability equals `P(x_l)`. -/
lemma codewordTransitionMatrix_apply_eq [Fintype X] (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} {p₁ p₂ : StateSub VG × (Fin q → X)} (hadj : (codewordGraph φ VG).Adj p₁ p₂) :
    codewordTransitionMatrix φ src VG p₁ p₂ = (wordPMF src q p₂.2).toReal := by
  classical
  rw [codewordTransitionMatrix_apply]
  simp [(codewordGraph_adj φ VG p₁ p₂).mp hadj]

lemma codewordTransitionMatrix_apply_of_not_adj [Fintype X] (φ : FSCode ch X q)
    (src : IIDSource X) {VG : Finset V} {p₁ p₂ : StateSub VG × (Fin q → X)}
    (hnot : ¬ (codewordGraph φ VG).Adj p₁ p₂) :
    codewordTransitionMatrix φ src VG p₁ p₂ = 0 := by
  classical
  rw [codewordTransitionMatrix_apply]
  have hne : φ.endState p₁.1.1 p₁.2 ≠ p₂.1.1 :=
    fun h ↦ hnot ((codewordGraph_adj φ VG p₁ p₂).mpr h)
  simp [hne]

lemma codewordTransitionMatrix_nonneg [Fintype X] (φ : FSCode ch X q) (src : IIDSource X)
    (VG : Finset V) (p₁ p₂ : StateSub VG × (Fin q → X)) :
    0 ≤ codewordTransitionMatrix φ src VG p₁ p₂ := by
  classical
  rw [codewordTransitionMatrix_apply]
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

lemma codewordTransitionMatrix_pos_iff [Fintype X] (φ : FSCode ch X q) (src : IIDSource X)
    (VG : Finset V) (p₁ p₂ : StateSub VG × (Fin q → X)) :
    0 < codewordTransitionMatrix φ src VG p₁ p₂ ↔ (codewordGraph φ VG).Adj p₁ p₂ := by
  classical
  rw [codewordTransitionMatrix_apply, codewordGraph_adj]
  split_ifs with h
  · exact iff_of_true (wordPMF_toReal_pos src q p₂.2) h
  · exact iff_of_false (lt_irrefl 0) h

/-- **Lemma 1, Part 1** (`state::lemma::graph_equivalence`, `paper.tex:528`): the codeword graph
$\mathcal{F}$ is irreducible. -/
theorem codewordGraph_isIrreducible (φ : FSCode ch X q) {VG : Finset V}
    (hVG : IsClosedIrredStateSet φ VG) :
    ((codewordGraph φ VG).adjMatrix ℝ).IsIrreducible := by
  classical
  let _ : Quiver (StateSub VG) := ((stateGraph φ VG).adjMatrix ℝ).toQuiver
  let _ : Quiver (StateSub VG × (Fin q → X)) := ((codewordGraph φ VG).adjMatrix ℝ).toQuiver
  have lift : ∀ {s t : StateSub VG} (p : Quiver.Path s t) (u : StateSub VG × (Fin q → X))
      (w₀ : Fin q → X), φ.endState u.1.1 u.2 = s.1 →
      ∃ q' : Quiver.Path u (t, w₀), 0 < q'.length := by
    intro s t p
    induction p with
    | nil =>
      intro u w₀ hus
      have hpos : 0 < (codewordGraph φ VG).adjMatrix ℝ u (s, w₀) := by
        rw [Digraph.adjMatrix_apply_of_adj ((codewordGraph_adj φ VG _ _).mpr hus)]
        exact zero_lt_one
      exact ⟨Quiver.Hom.toPath (PLift.up hpos), by simp⟩
    | @cons x y p' e ih =>
      intro u w₀ hus
      have hxy_adj : (stateGraph φ VG).Adj x y := by
        by_contra hnot
        have h0 := Digraph.adjMatrix_apply_of_not_adj (R := ℝ) hnot
        linarith [e.down]
      obtain ⟨w_x, hwx⟩ := (stateGraph_adj φ VG x y).mp hxy_adj
      obtain ⟨q₁, _⟩ := ih u w_x hus
      have hstep : 0 < (codewordGraph φ VG).adjMatrix ℝ (x, w_x) (y, w₀) := by
        rw [Digraph.adjMatrix_apply_of_adj ((codewordGraph_adj φ VG _ _).mpr hwx)]
        exact zero_lt_one
      exact ⟨q₁.cons (PLift.up hstep), by simp⟩
  refine ⟨fun i j ↦ by simp only [Digraph.adjMatrix_apply]; split_ifs <;> norm_num,
    fun p₁ p₂ ↦ ?_⟩
  let s : StateSub VG := ⟨φ.endState p₁.1.1 p₁.2, hVG.endState_mem p₁.1.2 p₁.2⟩
  obtain ⟨p, _⟩ := hVG.graph_isIrreducible.connected s p₂.1
  exact lift p p₁ p₂.2 rfl

/-- **Lemma 1, Part 2**: the codeword transition matrix $T^F$ is irreducible. -/
theorem codewordTransitionMatrix_isIrreducible [Fintype X] (φ : FSCode ch X q)
    (src : IIDSource X) {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    (codewordTransitionMatrix φ src VG).IsIrreducible := by
  classical
  refine (isIrreducible_iff_of_pos_iff (fun i j ↦ by
      simp only [Digraph.adjMatrix_apply]; split_ifs <;> norm_num)
    (codewordTransitionMatrix_nonneg φ src VG) fun i j ↦ ?_).mp
    (codewordGraph_isIrreducible φ hVG)
  rw [codewordTransitionMatrix_pos_iff, Digraph.adjMatrix_apply]
  by_cases h : (codewordGraph φ VG).Adj i j
  · simp only [h, ↓reduceIte, zero_lt_one]
  · simp only [h, ↓reduceIte, lt_self_iff_false]

lemma codewordTransitionMatrix_isStochasticMatrix [Fintype X] (φ : FSCode ch X q)
    (src : IIDSource X) {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    IsStochasticMatrix (codewordTransitionMatrix φ src VG) := by
  classical
  refine ⟨codewordTransitionMatrix_nonneg φ src VG, fun p₁ ↦ ?_⟩
  simp_rw [codewordTransitionMatrix_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have hinner (w : Fin q → X) :
      (∑ k : StateSub VG,
        if φ.endState p₁.1.1 p₁.2 = k.1 then (wordPMF src q w).toReal else 0) =
        (wordPMF src q w).toReal := by
    let k₀ : StateSub VG := ⟨φ.endState p₁.1.1 p₁.2, hVG.endState_mem p₁.1.2 p₁.2⟩
    rw [Finset.sum_eq_single k₀]
    · simp [k₀]
    · intro k _ hne
      have hne1 : φ.endState p₁.1.1 p₁.2 ≠ k.1 := fun h ↦ hne (Subtype.ext h.symm)
      simp [hne1]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  simp_rw [hinner]
  exact PMF.sum_toReal_eq_one (wordPMF src q)

lemma codewordTransitionMatrix_isUnichain [Fintype X] [DecidableEq V] [DecidableEq X]
    (φ : FSCode ch X q) (src : IIDSource X) {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    (codewordTransitionMatrix φ src VG).IsUnichain := by
  have : Nonempty (StateSub VG) := hVG.nonempty_stateSub
  have : Nonempty (Fin q → X) := ⟨fun _ ↦ src.nonempty.some⟩
  exact (codewordTransitionMatrix_isIrreducible φ src hVG).isUnichain
    (codewordTransitionMatrix_isStochasticMatrix φ src hVG)

/-- Product stationary distribution $\pi_F(v_i, w_j) = \pi_G(v_i) P(w_j)$ on $\mathcal{V}_F$
(`paper.tex:537`, Eq. (15)). -/
def codewordStationaryDist [Fintype X] (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (p : StateSub VG × (Fin q → X)) : ℝ :=
  stateStationaryDist φ src hVG p.1.1 * (wordPMF src q p.2).toReal

lemma codewordStationaryDist_def [Fintype X] (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    codewordStationaryDist φ src hVG =
      fun p ↦ stateStationaryDist φ src hVG p.1.1 * (wordPMF src q p.2).toReal := by
  ext p
  simp only [codewordStationaryDist]

@[simp]
lemma codewordStationaryDist_apply [Fintype X] (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (p : StateSub VG × (Fin q → X)) :
    codewordStationaryDist φ src hVG p =
      stateStationaryDist φ src hVG p.1.1 * (wordPMF src q p.2).toReal := by
  simp only [codewordStationaryDist]

lemma codewordStationaryDist_isProbDist [Fintype X] (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    IsProbDist (codewordStationaryDist φ src hVG) := by
  refine isProbDist_iff.mpr ⟨fun p ↦ mul_nonneg
    (stateStationaryDist_nonneg φ src hVG p.1.1) ENNReal.toReal_nonneg, ?_⟩
  simp_rw [codewordStationaryDist_apply, Fintype.sum_prod_type, ← Finset.mul_sum,
    PMF.sum_toReal_eq_one (wordPMF src q), mul_one]
  rw [sum_stateSub_eq_univ VG _ (fun v hv ↦ stateStationaryDist_eq_zero_of_notMem φ src hVG hv),
    (stateStationaryDist_isProbDist φ src hVG).sum_eq_one]

lemma codewordStationaryDist_isStationary [Fintype X] (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    IsStationaryMeasure (codewordTransitionMatrix φ src VG) (codewordStationaryDist φ src hVG) := by
  classical
  rw [isStationaryMeasure_iff]
  ext ⟨k, l⟩
  simp only [Matrix.vecMul, dotProduct, codewordStationaryDist_apply,
    codewordTransitionMatrix_apply, Fintype.sum_prod_type]
  have hrow (i : StateSub VG) :
      (∑ j : Fin q → X,
        stateStationaryDist φ src hVG i.1 * (wordPMF src q j).toReal *
          if φ.endState i.1 j = k.1 then (wordPMF src q l).toReal else 0) =
        stateStationaryDist φ src hVG i.1 * stateMatrix φ src VG i k *
          (wordPMF src q l).toReal := by
    rw [stateMatrix_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  simp_rw [hrow, ← Finset.sum_mul]
  have hstat := congrFun (stateStationaryDist_isStationary_sub φ src hVG) k
  simp only [Matrix.vecMul, dotProduct] at hstat
  rw [hstat]

/-- **Lemma 1, Eq. (15)** (`paper.tex:537`): the unique stationary distribution of $T^F$ is
$\pi_F(v_i, w_j) = \pi_G(v_i) P(w_j)$. -/
theorem codewordStationaryDist_eq [Fintype X] [DecidableEq V] [DecidableEq X]
    (φ : FSCode ch X q) (src : IIDSource X) {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG)
    (p : StateSub VG × (Fin q → X)) :
    (codewordTransitionMatrix_isUnichain φ src hVG).stationary p =
      stateStationaryDist φ src hVG p.1.1 * (wordPMF src q p.2).toReal := by
  have heq : (codewordTransitionMatrix_isUnichain φ src hVG).stationary =
      codewordStationaryDist φ src hVG :=
    ((codewordTransitionMatrix_isUnichain φ src hVG).eq_stationary
      (codewordStationaryDist_isProbDist φ src hVG)
      (codewordStationaryDist_isStationary φ src hVG)).symm
  rw [heq, codewordStationaryDist_apply]

/-- Initial distribution on `StateSub VG × (Fin q → X)` starting from `φ.startState` with
`wordPMF src q`. -/
def initCodewordDist [Fintype X] (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (_ : IsClosedIrredStateSet φ VG) (p : StateSub VG × (Fin q → X)) : ℝ := by
  classical
  exact if p.1.1 = φ.startState then (wordPMF src q p.2).toReal else 0

lemma initCodewordDist_def [Fintype X] [DecidableEq V] (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    initCodewordDist φ src hVG =
      fun p ↦ if p.1.1 = φ.startState then (wordPMF src q p.2).toReal else 0 := by
  classical ext p; simp only [initCodewordDist]; congr!

@[simp]
lemma initCodewordDist_apply [Fintype X] [DecidableEq V] (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (p : StateSub VG × (Fin q → X)) :
    initCodewordDist φ src hVG p =
      if p.1.1 = φ.startState then (wordPMF src q p.2).toReal else 0 := by
  rw [initCodewordDist_def]

lemma initCodewordDist_isProbDist [Fintype X] (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    IsProbDist (initCodewordDist φ src hVG) := by
  classical
  refine isProbDist_iff.mpr ⟨fun p ↦ ?_, ?_⟩
  · rw [initCodewordDist_apply]
    split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  · simp_rw [initCodewordDist_apply, Fintype.sum_prod_type]
    let v₀ : StateSub VG := ⟨φ.startState, hVG.startState_mem⟩
    rw [Finset.sum_eq_single v₀]
    · simp only [v₀, ↓reduceIte]
      exact PMF.sum_toReal_eq_one (wordPMF src q)
    · intro v _ hv
      have hne : v.1 ≠ φ.startState := fun h ↦ hv (Subtype.ext h)
      simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

private lemma initCodewordDist_toPMF_singleton [Fintype X] [MeasurableSpace V]
    [MeasurableSingletonClass V] [MeasurableSpace X] [MeasurableSingletonClass X]
    (φ : FSCode ch X q) (src : IIDSource X) {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG)
    [DecidableEq V] (p : StateSub VG × (Fin q → X)) :
    (initCodewordDist_isProbDist φ src hVG).toPMF.toMeasure {p} =
      if p.1.1 = φ.startState then wordPMF src q p.2 else 0 := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton p), IsProbDist.toPMF_apply,
    initCodewordDist_apply]
  split_ifs
  · exact ENNReal.ofReal_toReal ((wordPMF src q).apply_ne_top p.2)
  · simp

private lemma toKernel_codewordTransitionMatrix_apply_singleton [Fintype X]
    [DecidableEq V] [DecidableEq X] [MeasurableSpace V] [MeasurableSingletonClass V]
    [MeasurableSpace X] [MeasurableSingletonClass X] (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (a b : StateSub VG × (Fin q → X)) :
    Matrix.rowStochastic.toKernel
      (IsStochasticMatrix.toRowStochastic
        (codewordTransitionMatrix_isStochasticMatrix φ src hVG)) a {b} =
      if φ.endState a.1.1 a.2 = b.1.1 then wordPMF src q b.2 else 0 := by
  rw [Matrix.rowStochastic.toKernel_apply_singleton, ← ENNReal.ofReal_coe_nnreal,
    IsStochasticMatrix.coe_toRowStochastic_apply, codewordTransitionMatrix_apply]
  split_ifs
  · exact ENNReal.ofReal_toReal ((wordPMF src q).apply_ne_top b.2)
  · simp

/-- Restricted codeword-graph sequence in `StateSub VG × (Fin q → X)`. -/
def encodeCodewordSubSeq (φ : FSCode ch X q) {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG)
    (xs : ℕ → (Fin q → X)) (n : ℕ) : StateSub VG × (Fin q → X) :=
  (⟨encodeStateSeq φ xs n, encodeStateSeq_mem_of_isClosedIrred hVG xs n⟩, xs n)

lemma encodeCodewordSubSeq_def (φ : FSCode ch X q) {VG : Finset V}
    (hVG : IsClosedIrredStateSet φ VG) (xs : ℕ → (Fin q → X)) (n : ℕ) :
    encodeCodewordSubSeq φ hVG xs n =
      (⟨encodeStateSeq φ xs n, encodeStateSeq_mem_of_isClosedIrred hVG xs n⟩, xs n) := by
  simp only [encodeCodewordSubSeq]

private lemma measurable_encodeCodewordSubSeq [Finite X] [MeasurableSpace V]
    [MeasurableSingletonClass V] [MeasurableSpace X] [MeasurableSingletonClass X]
    (φ : FSCode ch X q) {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    ∀ n : ℕ, Measurable (fun xs : ℕ → (Fin q → X) ↦ encodeCodewordSubSeq φ hVG xs n)
  | 0 => by
    have h0 : (fun xs : ℕ → (Fin q → X) ↦ encodeCodewordSubSeq φ hVG xs 0) =
        fun xs ↦ (⟨φ.startState, hVG.startState_mem⟩, xs 0) :=
      funext fun xs ↦ by simp [encodeCodewordSubSeq_def]
    rw [h0]
    exact measurable_const.prodMk (measurable_pi_apply 0)
  | n + 1 => by
    let step : (StateSub VG × (Fin q → X)) × (Fin q → X) → StateSub VG × (Fin q → X) :=
      fun ⟨p, w⟩ ↦ (⟨φ.endState p.1.1 p.2, hVG.endState_mem p.1.2 p.2⟩, w)
    have hstep : Measurable step := measurable_of_countable step
    have hsucc : (fun xs : ℕ → (Fin q → X) ↦ encodeCodewordSubSeq φ hVG xs (n + 1)) =
        step ∘ (fun xs ↦ (encodeCodewordSubSeq φ hVG xs n, xs (n + 1))) :=
      funext fun xs ↦ by simp [encodeCodewordSubSeq_def, step]
    rw [hsucc]
    exact hstep.comp
      ((measurable_encodeCodewordSubSeq φ hVG n).prodMk (measurable_pi_apply (n + 1)))

/-- **Lemma 1, Markov chain identification** (`state::lemma::graph_equivalence`, `paper.tex:528`):
driven by i.i.d. `wordPMF src q` under `Measure.infinitePi`, the codeword sequence has path law
`markovChainLaw` with initial distribution `initCodewordDist` and transition kernel
`codewordTransitionMatrix`. -/
theorem encodeCodewordSeq_hasLaw_markovChainLaw [Fintype X] [DecidableEq V] [DecidableEq X]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (φ : FSCode ch X q) (src : IIDSource X) {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    HasLaw (fun xs n ↦ encodeCodewordSubSeq φ hVG xs n)
      (markovChainLaw (initCodewordDist_isProbDist φ src hVG).toPMF.toMeasure
        (Matrix.rowStochastic.toKernel
          (IsStochasticMatrix.toRowStochastic
            (codewordTransitionMatrix_isStochasticMatrix φ src hVG))))
      (Measure.infinitePi (fun _ : ℕ ↦ (wordPMF src q).toMeasure)) := by
  classical
  let μ := Measure.infinitePi (fun _ : ℕ ↦ (wordPMF src q).toMeasure)
  let ν := (initCodewordDist_isProbDist φ src hVG).toPMF.toMeasure
  let κ := Matrix.rowStochastic.toKernel
    (IsStochasticMatrix.toRowStochastic (codewordTransitionMatrix_isStochasticMatrix φ src hVG))
  change HasLaw (fun xs n ↦ encodeCodewordSubSeq φ hVG xs n) (markovChainLaw ν κ) μ
  have hmeas : ∀ n, AEMeasurable (fun xs : ℕ → (Fin q → X) ↦ encodeCodewordSubSeq φ hVG xs n) μ :=
    fun n ↦ (measurable_encodeCodewordSubSeq φ hVG n).aemeasurable
  refine (hasLaw_markovChainLaw_iff_prefixLaw_singleton ν κ hmeas).mpr fun n w ↦ ?_
  rw [prefixLaw_singleton_eq_measure hmeas w]
  by_cases hvalid : (w 0).1.1 = φ.startState ∧
      ∀ i : Fin n, φ.endState (w i.castSucc).1.1 (w i.castSucc).2 = (w i.succ).1.1
  · have hevent : {xs : ℕ → (Fin q → X) | ∀ i : Fin (n + 1),
        encodeCodewordSubSeq φ hVG xs i = w i} =
        ((Finset.range (n + 1) : Finset ℕ) : Set ℕ).pi
          (fun k ↦ if hk : k < n + 1 then {(w ⟨k, hk⟩).2} else Set.univ) := by
      ext xs
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
      constructor
      · intro h k hk
        simp only [hk, ↓reduceDIte, Set.mem_singleton_iff]
        exact congrArg Prod.snd (h ⟨k, hk⟩)
      · intro h i
        have hxs : ∀ j : Fin (n + 1), xs j = (w j).2 := fun j ↦ by
          have hj := h j.1 j.2
          simpa [j.2] using hj
        have hstate : ∀ (k : ℕ) (hk : k < n + 1),
            encodeStateSeq φ xs k = (w ⟨k, hk⟩).1.1 := fun k ↦ by
          induction k with
          | zero => intro hk; simp [hvalid.1]
          | succ k ih =>
            intro hk
            have hk' : k < n + 1 := Nat.lt_of_succ_lt hk
            rw [encodeStateSeq_succ, ih hk', hxs ⟨k, hk'⟩]
            exact hvalid.2 ⟨k, Nat.succ_lt_succ_iff.mp hk⟩
        rw [encodeCodewordSubSeq_def]
        exact Prod.ext (Subtype.ext (hstate i.1 i.2)) (hxs i)
    rw [hevent, Measure.infinitePi_pi]
    · have hprod : (∏ i ∈ Finset.range (n + 1),
          (wordPMF src q).toMeasure
            (if hi : i < n + 1 then {(w ⟨i, hi⟩).2} else Set.univ)) =
          ∏ i : Fin (n + 1), wordPMF src q (w i).2 := by
        rw [← Fin.prod_univ_eq_prod_range (fun i ↦ (wordPMF src q).toMeasure
          (if hi : i < n + 1 then {(w ⟨i, hi⟩).2} else Set.univ))]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [i.isLt, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      rw [hprod, initCodewordDist_toPMF_singleton]
      simp only [hvalid.1, ↓reduceIte]
      have hκ : ∀ i : Fin n, κ (w i.castSucc) {w i.succ} = wordPMF src q (w i.succ).2 :=
        fun i ↦ by
          rw [toKernel_codewordTransitionMatrix_apply_singleton φ src hVG]
          simp [hvalid.2 i]
      simp_rw [hκ]
      exact Fin.prod_univ_succ (fun i : Fin (n + 1) ↦ wordPMF src q (w i).2)
    · intro k hk
      rw [Finset.mem_range] at hk
      simp [hk]
  · have hempty : {xs : ℕ → (Fin q → X) | ∀ i : Fin (n + 1),
        encodeCodewordSubSeq φ hVG xs i = w i} = ∅ := by
      ext xs
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      apply hvalid
      refine ⟨?_, fun i ↦ ?_⟩
      · have h0 := congrArg (fun p ↦ p.1.1) (h 0)
        simp only [encodeCodewordSubSeq_def, Fin.val_zero, encodeStateSeq_zero] at h0
        exact h0.symm
      · have h1 := congrArg (fun p ↦ p.1.1) (h i.castSucc)
        have h2 := congrArg Prod.snd (h i.castSucc)
        have h3 := congrArg (fun p ↦ p.1.1) (h i.succ)
        simp only [encodeCodewordSubSeq_def, Fin.val_castSucc, Fin.val_succ] at h1 h2 h3
        rw [← h1, ← h2, ← h3, encodeStateSeq_succ]
    rw [hempty, measure_empty]
    by_cases h0 : (w 0).1.1 = φ.startState
    · have hex : ∃ i : Fin n,
          φ.endState (w i.castSucc).1.1 (w i.castSucc).2 ≠ (w i.succ).1.1 := by
        by_contra hall
        push Not at hall
        exact hvalid ⟨h0, hall⟩
      obtain ⟨i₀, hi₀⟩ := hex
      have hprod0 : (∏ i : Fin n, κ (w i.castSucc) {w i.succ}) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) <| by
          rw [toKernel_codewordTransitionMatrix_apply_singleton φ src hVG]
          simp [hi₀]
      rw [hprod0, mul_zero]
    · rw [initCodewordDist_toPMF_singleton]
      simp [h0]

end CodewordGraphLemma1

section ExpectationsAndFlowConservation

variable {V : Type*} [Fintype V] {ch : CostlyChannel V} {X : Type*} [Fintype X] {q : ℕ}

/-- Expected codeword length $\mathbb{E}(L) = \sum_{i,j} L(y_{\{i,j\}}) \pi_G(v_i) P(x_j)$
(`paper.tex:547`, Eq. (16)). -/
def expectedCodewordLength (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) : ℝ :=
  ∑ p : StateSub VG × (Fin q → X),
    codewordStationaryDist φ src hVG p * ((φ.codewalk p.1.1 p.2).length : ℝ)

lemma expectedCodewordLength_def (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    expectedCodewordLength φ src hVG =
      ∑ p : StateSub VG × (Fin q → X),
        codewordStationaryDist φ src hVG p * ((φ.codewalk p.1.1 p.2).length : ℝ) := by
  simp only [expectedCodewordLength]

lemma expectedCodewordLength_ge_one (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    1 ≤ expectedCodewordLength φ src hVG := by
  have hprob := codewordStationaryDist_isProbDist φ src hVG
  rw [expectedCodewordLength_def, ← hprob.sum_eq_one]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hlen : (1 : ℝ) ≤ (φ.codewalk p.1.1 p.2).length := by
    exact_mod_cast φ.pos_length p.1.1 p.2
  exact le_mul_of_one_le_right (hprob.nonneg p) hlen

/-- Expected edge occurrence count $\mathbb{E}(N_e) = \sum_{y_{i,j}} N_e(y_{i,j}) \pi_G(v_i) P(x_j)$
(`paper.tex:556`, Eq. (17)). -/
def expectedEdgeCount (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (e : V × V) : ℝ := by
  classical
  exact ∑ p : StateSub VG × (Fin q → X),
    codewordStationaryDist φ src hVG p *
      (countEdgeOcc e (walkEdges ch (φ.codewalk p.1.1 p.2)) : ℝ)

lemma expectedEdgeCount_def [DecidableEq V] (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (e : V × V) :
    expectedEdgeCount φ src hVG e =
      ∑ p : StateSub VG × (Fin q → X),
        codewordStationaryDist φ src hVG p *
          (countEdgeOcc e (walkEdges ch (φ.codewalk p.1.1 p.2)) : ℝ) := by
  classical
  simp only [expectedEdgeCount]
  congr!

lemma expectedEdgeCount_nonneg (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (e : V × V) :
    0 ≤ expectedEdgeCount φ src hVG e := by
  classical
  rw [expectedEdgeCount_def]
  exact Finset.sum_nonneg fun p _ ↦
    mul_nonneg ((codewordStationaryDist_isProbDist φ src hVG).nonneg p) (Nat.cast_nonneg _)

/-- Expansion factor $f = \mathbb{E}(L) / q$ of a finite-state code (`paper.tex:629`). -/
def expansionFactor (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) : ℝ :=
  expectedCodewordLength φ src hVG / (q : ℝ)

lemma expansionFactor_def (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    expansionFactor φ src hVG = expectedCodewordLength φ src hVG / (q : ℝ) := by
  simp only [expansionFactor]

lemma expansionFactor_pos (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (hq : 1 ≤ q) :
    0 < expansionFactor φ src hVG := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  exact div_pos (lt_of_lt_of_le zero_lt_one (expectedCodewordLength_ge_one φ src hVG)) hq_pos

lemma expectedCodewordLength_eq_mul_expansionFactor (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (hq : 1 ≤ q) :
    expectedCodewordLength φ src hVG = (q : ℝ) * expansionFactor φ src hVG := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  rw [expansionFactor_def, mul_div_cancel₀ _ hq0]

/-- Sum of expected edge counts equals expected codeword length:
$\sum_{e \in \mathcal{V} \times \mathcal{V}} \mathbb{E}(N_e) = \mathbb{E}(L)$. -/
theorem sum_expectedEdgeCount_eq_expectedCodewordLength (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    ∑ e : V × V, expectedEdgeCount φ src hVG e = expectedCodewordLength φ src hVG := by
  classical
  simp_rw [expectedEdgeCount_def, Finset.sum_comm (s := Finset.univ)
    (t := (Finset.univ : Finset (StateSub VG × (Fin q → X)))), ← Finset.mul_sum,
    ← Nat.cast_sum, sum_countEdgeOcc, length_walkEdges, expectedCodewordLength_def]

private lemma arrowWalk_in_out_count [DecidableEq V] (i : V) :
    ∀ {s t : V} (p : ArrowWalk ch.graph.AdjHom s t),
      (∑ j : V, countEdgeOcc (j, i) (walkEdges ch p)) + (if s = i then 1 else 0) =
        (∑ j : V, countEdgeOcc (i, j) (walkEdges ch p)) + (if t = i then 1 else 0) := by
  let _ : Quiver V := ⟨ch.graph.AdjHom⟩
  intro s t p
  induction p with
  | nil => simp [countEdgeOcc_def]
  | @cons x y p' e ih =>
    rw [walkEdges_cons]
    simp_rw [countEdgeOcc_append]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hin : (∑ j : V, countEdgeOcc (j, i) [(x, y)]) = if y = i then 1 else 0 := by
      by_cases hy : y = i
      · subst hy
        rw [Finset.sum_eq_single x]
        · simp [countEdgeOcc_def]
        · intro j _ hne
          simp [countEdgeOcc_def, Prod.ext_iff, Ne.symm hne]
        · intro h
          exact False.elim (h (Finset.mem_univ _))
      · simp [countEdgeOcc_def, hy]
    have hout : (∑ j : V, countEdgeOcc (i, j) [(x, y)]) = if x = i then 1 else 0 := by
      by_cases hx : x = i
      · subst hx
        rw [Finset.sum_eq_single y]
        · simp [countEdgeOcc_def]
        · intro j _ hne
          simp [countEdgeOcc_def, Prod.ext_iff, Ne.symm hne]
        · intro h
          exact False.elim (h (Finset.mem_univ _))
      · simp [countEdgeOcc_def, hx]
    rw [hin, hout]
    omega

/-- **Flow conservation for expected edge counts**: for every vertex `i : V`, the expected incoming
edge count equals the expected outgoing edge count:
$\sum_j \mathbb{E}[N_{(j, i)}] = \sum_j \mathbb{E}[N_{(i, j)}]$. -/
theorem expectedEdgeCount_flowConservation (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) (i : V) :
    ∑ j : V, expectedEdgeCount φ src hVG (j, i) =
      ∑ j : V, expectedEdgeCount φ src hVG (i, j) := by
  classical
  simp_rw [expectedEdgeCount_def, Finset.sum_comm (s := Finset.univ)
    (t := (Finset.univ : Finset (StateSub VG × (Fin q → X)))), ← Finset.mul_sum, ← Nat.cast_sum]
  have hsum : ∑ p : StateSub VG × (Fin q → X),
      codewordStationaryDist φ src hVG p *
        ((∑ j : V, countEdgeOcc (j, i) (walkEdges ch (φ.codewalk p.1.1 p.2)) : ℕ) : ℝ) +
      ∑ p : StateSub VG × (Fin q → X),
      codewordStationaryDist φ src hVG p * (if p.1.1 = i then (1 : ℝ) else 0) =
      ∑ p : StateSub VG × (Fin q → X),
      codewordStationaryDist φ src hVG p *
        ((∑ j : V, countEdgeOcc (i, j) (walkEdges ch (φ.codewalk p.1.1 p.2)) : ℕ) : ℝ) +
      ∑ p : StateSub VG × (Fin q → X),
      codewordStationaryDist φ src hVG p * (if φ.endState p.1.1 p.2 = i then (1 : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← mul_add, ← mul_add]
    congr 1
    have hnat := congrArg (Nat.cast (R := ℝ))
      (arrowWalk_in_out_count i (φ.codewalk p.1.1 p.2))
    simpa [Nat.cast_add, apply_ite Nat.cast] using hnat
  have hL : (∑ p : StateSub VG × (Fin q → X),
      codewordStationaryDist φ src hVG p * (if p.1.1 = i then (1 : ℝ) else 0)) =
      stateStationaryDist φ src hVG i := by
    simp_rw [codewordStationaryDist_apply, Fintype.sum_prod_type]
    have hrow (u : StateSub VG) :
        (∑ w : Fin q → X, stateStationaryDist φ src hVG u.1 * (wordPMF src q w).toReal *
          if u.1 = i then (1 : ℝ) else 0) =
          if u.1 = i then stateStationaryDist φ src hVG u.1 else 0 := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul,
        PMF.sum_toReal_eq_one (wordPMF src q), one_mul]
      split_ifs <;> simp
    simp_rw [hrow]
    by_cases hi : i ∈ VG
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro u _ hu
        have hne : u.1 ≠ i := fun h ↦ hu (Subtype.ext h)
        simp [hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · rw [stateStationaryDist_eq_zero_of_notMem φ src hVG hi]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hne : u.1 ≠ i := fun h ↦ hi (h ▸ u.2)
      simp [hne]
  have hR : (∑ p : StateSub VG × (Fin q → X),
      codewordStationaryDist φ src hVG p *
        (if φ.endState p.1.1 p.2 = i then (1 : ℝ) else 0)) =
      stateStationaryDist φ src hVG i := by
    simp_rw [codewordStationaryDist_apply, Fintype.sum_prod_type]
    have hrow (u : StateSub VG) :
        (∑ w : Fin q → X, stateStationaryDist φ src hVG u.1 * (wordPMF src q w).toReal *
          if φ.endState u.1 w = i then (1 : ℝ) else 0) =
          stateStationaryDist φ src hVG u.1 * stateTransitionFull φ src u.1 i := by
      rw [stateTransitionFull_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      split_ifs <;> ring
    simp_rw [hrow]
    rw [sum_stateSub_eq_univ VG
      (fun u ↦ stateStationaryDist φ src hVG u * stateTransitionFull φ src u i)
      (fun u hu ↦ by rw [stateStationaryDist_eq_zero_of_notMem φ src hVG hu, zero_mul])]
    exact congrFun (stateStationaryDist_isStationary φ src hVG) i
  linarith

private theorem tendsto_cesaro_codewordObservable_integral
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (φ : FSCode ch X q) (src : IIDSource X) {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG)
    (g : StateSub VG × (Fin q → X) → ℝ) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∫ xs : ℕ → (Fin q → X),
        (∑ m ∈ Finset.range N, g (encodeCodewordSubSeq φ hVG xs m))
          ∂Measure.infinitePi (fun _ : ℕ ↦ (wordPMF src q).toMeasure))
      atTop (𝓝 (∑ p : StateSub VG × (Fin q → X), codewordStationaryDist φ src hVG p * g p)) := by
  classical
  let _ : MeasurableSpace V := ⊤
  have _ : DiscreteMeasurableSpace V := ⟨fun _ ↦ trivial⟩
  let μ := Measure.infinitePi (fun _ : ℕ ↦ (wordPMF src q).toMeasure)
  let ν := (initCodewordDist_isProbDist φ src hVG).toPMF.toMeasure
  let κ := Matrix.rowStochastic.toKernel
    (IsStochasticMatrix.toRowStochastic (codewordTransitionMatrix_isStochasticMatrix φ src hVG))
  have hint_m (m : ℕ) :
      ∫ xs : ℕ → (Fin q → X), g (encodeCodewordSubSeq φ hVG xs m) ∂μ =
        ∑ p : StateSub VG × (Fin q → X),
          (initCodewordDist φ src hVG ᵥ* codewordTransitionMatrix φ src VG ^ m) p * g p := by
    have hlaw := ProbabilityTheory.HasLaw.eval_markovChainLaw ν κ
      (encodeCodewordSeq_hasLaw_markovChainLaw φ src hVG) m
    have hg_meas : AEStronglyMeasurable g
        ((κ ^ m : Kernel (StateSub VG × (Fin q → X)) (StateSub VG × (Fin q → X))) ∘ₘ ν) :=
      (measurable_of_countable g).stronglyMeasurable.aestronglyMeasurable
    have hg_int : Integrable g
        ((κ ^ m : Kernel (StateSub VG × (Fin q → X)) (StateSub VG × (Fin q → X))) ∘ₘ ν) := by
      have : Nonempty (StateSub VG × (Fin q → X)) :=
        ⟨(⟨φ.startState, hVG.startState_mem⟩, fun _ ↦ src.nonempty.some)⟩
      exact Integrable.of_bound hg_meas (Finset.univ.sup' Finset.univ_nonempty fun p ↦ ‖g p‖)
        (Filter.Eventually.of_forall fun p ↦ Finset.le_sup' (fun p ↦ ‖g p‖) (Finset.mem_univ p))
    rw [show (fun xs ↦ g (encodeCodewordSubSeq φ hVG xs m)) =
        g ∘ (fun xs ↦ encodeCodewordSubSeq φ hVG xs m) from rfl,
      hlaw.integral_comp hg_meas, integral_fintype hg_int]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [smul_eq_mul]
    congr 1
    have hnn : ((((κ ^ m) ∘ₘ ν) {p}).toNNReal : ℝ) = ((κ ^ m) ∘ₘ ν).real {p} := by
      rw [Measure.real_def, ← ENNReal.coe_toReal, ENNReal.coe_toNNReal (measure_ne_top _ _)]
    rw [← hnn, ProbabilityTheory.Kernel.comp_apply_singleton_eq_vecMul, Matrix.vecMul, dotProduct,
      NNReal.coe_sum, Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [NNReal.coe_mul, Kernel.toMatrix_pow, Matrix.rowStochastic.toMatrix_toKernel,
      IsStochasticMatrix.coe_toRowStochastic_pow_apply]
    congr 1
    have ha : ((ν {a}).toNNReal : ℝ) = (ν {a}).toReal := by
      rw [← ENNReal.coe_toReal, ENNReal.coe_toNNReal (measure_ne_top _ _)]
    rw [ha, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
      (initCodewordDist_isProbDist φ src hVG).toReal_toPMF_apply]
  have hint_eq (N : ℕ) :
      ∫ xs : ℕ → (Fin q → X),
          (∑ m ∈ Finset.range N, g (encodeCodewordSubSeq φ hVG xs m))
            ∂Measure.infinitePi (fun _ : ℕ ↦ (wordPMF src q).toMeasure) =
        ∑ m ∈ Finset.range N, ∑ p : StateSub VG × (Fin q → X),
          (initCodewordDist φ src hVG ᵥ* codewordTransitionMatrix φ src VG ^ m) p * g p := by
    change ∫ xs : ℕ → (Fin q → X),
        (∑ m ∈ Finset.range N, g (encodeCodewordSubSeq φ hVG xs m)) ∂μ = _
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun m _ ↦ hint_m m
    · intro m _
      have hg : Measurable (fun xs ↦ g (encodeCodewordSubSeq φ hVG xs m)) :=
        (measurable_of_countable g).comp (measurable_encodeCodewordSubSeq φ hVG m)
      have : Nonempty (StateSub VG × (Fin q → X)) :=
        ⟨(⟨φ.startState, hVG.startState_mem⟩, fun _ ↦ src.nonempty.some)⟩
      exact Integrable.of_bound hg.aestronglyMeasurable
        (Finset.univ.sup' Finset.univ_nonempty fun p : StateSub VG × (Fin q → X) ↦ ‖g p‖)
        (Filter.Eventually.of_forall fun xs ↦
          Finset.le_sup' (fun p ↦ ‖g p‖) (Finset.mem_univ _))
  simp_rw [hint_eq]
  have hU := codewordTransitionMatrix_isUnichain φ src hVG
  have hlim := hU.tendsto_cesaro_vecMul_pow_of_isProbDist (initCodewordDist_isProbDist φ src hVG)
  have hcoord (p : StateSub VG × (Fin q → X)) :
      Tendsto (fun N : ℕ ↦
        ((1 / (N : ℝ)) • ∑ m ∈ Finset.range N,
          initCodewordDist φ src hVG ᵥ* codewordTransitionMatrix φ src VG ^ m) p)
        atTop (𝓝 (codewordStationaryDist φ src hVG p)) := by
    have hp := (tendsto_pi_nhds.mp hlim) p
    rwa [codewordStationaryDist_eq] at hp
  have hsum := tendsto_finsetSum Finset.univ fun p (_ : p ∈ Finset.univ) ↦
    (hcoord p).mul (tendsto_const_nhds (x := g p))
  refine hsum.congr fun N ↦ ?_
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring

/-- **Eq. (16)** (`paper.tex:547`): Cesàro limit of the expected codeword length under the i.i.d.
source `wordPMF src q` equals `expectedCodewordLength φ src hVG`. -/
theorem tendsto_cesaro_expectedCodewordLength [MeasurableSpace X] [MeasurableSingletonClass X]
    (φ : FSCode ch X q) (src : IIDSource X) {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∫ xs : ℕ → (Fin q → X),
        (∑ m ∈ Finset.range N, ((φ.codewalk (encodeStateSeq φ xs m) (xs m)).length : ℝ))
          ∂Measure.infinitePi (fun _ : ℕ ↦ (wordPMF src q).toMeasure))
      atTop (𝓝 (expectedCodewordLength φ src hVG)) := by
  rw [expectedCodewordLength_def]
  exact (tendsto_cesaro_codewordObservable_integral φ src hVG
    (fun p ↦ (φ.codewalk p.1.1 p.2).length)).congr fun N ↦ by rfl

/-- **Eq. (17)** (`paper.tex:556`): Cesàro limit of the expected edge occurrence count under the
i.i.d. source `wordPMF src q` equals `expectedEdgeCount φ src hVG e`. -/
theorem tendsto_cesaro_expectedEdgeCount [DecidableEq V]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (φ : FSCode ch X q) (src : IIDSource X) {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG)
    (e : V × V) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∫ xs : ℕ → (Fin q → X),
        (∑ m ∈ Finset.range N,
          (countEdgeOcc e (walkEdges ch (φ.codewalk (encodeStateSeq φ xs m) (xs m))) : ℝ))
          ∂Measure.infinitePi (fun _ : ℕ ↦ (wordPMF src q).toMeasure))
      atTop (𝓝 (expectedEdgeCount φ src hVG e)) := by
  classical
  rw [expectedEdgeCount_def]
  exact (tendsto_cesaro_codewordObservable_integral φ src hVG
    (fun p ↦ (countEdgeOcc e (walkEdges ch (φ.codewalk p.1.1 p.2)) : ℝ))).congr fun N ↦ by rfl

end ExpectationsAndFlowConservation

section ConcreteWitness

/-- Concrete 1-step binary `FSCode` on `flashMemoryChannel` (non-vacuity witness). -/
def flashOneStepCode : FSCode flashMemoryChannel Bool 1 where
  endState v w := (v.2, w 0)
  codewalk v w :=
    let hadj : flashMemoryChannel.graph.Adj v (v.2, w 0) :=
      show flashGraph.Adj v (v.2, w 0) from rfl
    (ArrowWalk.nil v).cons (PLift.up hadj)
  pos_length _ _ := by simp
  prefix_free v := InformationTheory.isPrefixFreeCode_iff_forall_prefix.mpr fun w₁ w₂ hpref ↦ by
    have h1 : walkEdges flashMemoryChannel
        ((ArrowWalk.nil v).cons
          (PLift.up (show flashMemoryChannel.graph.Adj v (v.2, w₁ 0) from rfl))) =
        [(v, (v.2, w₁ 0))] := by simp
    have h2 : walkEdges flashMemoryChannel
        ((ArrowWalk.nil v).cons
          (PLift.up (show flashMemoryChannel.graph.Adj v (v.2, w₂ 0) from rfl))) =
        [(v, (v.2, w₂ 0))] := by simp
    change walkEdges flashMemoryChannel ((ArrowWalk.nil v).cons _) <+:
      walkEdges flashMemoryChannel ((ArrowWalk.nil v).cons _) at hpref
    rw [h1, h2] at hpref
    obtain ⟨t, ht⟩ := hpref
    simp only [List.singleton_append, List.cons.injEq, Prod.mk.injEq] at ht
    ext i
    rw [Fin.eq_zero i]
    exact ht.1.2.2
  startState := (false, false)

/-- Non-vacuity witness: the 4-state SLC NAND `flashMemoryChannel` supports an `FSCode`
with closed irreducible component `Finset.univ`. -/
theorem flashOneStepCode_isClosedIrredStateSet :
    IsClosedIrredStateSet flashOneStepCode Finset.univ := by
  refine ⟨Finset.mem_univ _, fun _ _ _ ↦ Finset.mem_univ _, ?_⟩
  classical
  have hirr := flashMemoryChannel.irreducible
  have hirr_nonneg : ∀ a b : StateSub (Finset.univ : Finset (Bool × Bool)),
      0 ≤ (stateGraph flashOneStepCode Finset.univ).adjMatrix ℝ a b := fun a b ↦ by
    simp only [Digraph.adjMatrix_apply]; split_ifs <;> norm_num
  rw [Matrix.isIrreducible_iff_exists_pow_pos hirr_nonneg]
  rw [Matrix.isIrreducible_iff_exists_pow_pos hirr.nonneg] at hirr
  rintro ⟨u, _⟩ ⟨v, _⟩
  obtain ⟨k, hk, hpos⟩ := hirr u v
  refine ⟨k, hk, ?_⟩
  have hsub : ∀ m : ℕ, ∀ a b : StateSub (Finset.univ : Finset (Bool × Bool)),
      (((stateGraph flashOneStepCode Finset.univ).adjMatrix ℝ) ^ m) a b =
        ((flashMemoryChannel.graph.adjMatrix ℝ) ^ m) a.1 b.1 := by
    intro m
    induction m with
    | zero =>
      intro a b
      by_cases h : a = b
      · subst h; simp
      · have h1 : a.1 ≠ b.1 := fun he ↦ h (Subtype.ext he)
        simp [pow_zero, h, h1]
    | succ m ih =>
      intro a b
      simp only [pow_succ, Matrix.mul_apply, ih]
      refine Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun x _ ↦ ⟨⟨x, Finset.mem_univ _⟩, Finset.mem_univ _, rfl⟩)
        fun x _ ↦ ?_
      congr 1
      have hadj : (stateGraph flashOneStepCode Finset.univ).Adj x b ↔
          flashMemoryChannel.graph.Adj x.1 b.1 := by
        simp only [stateGraph_adj, flashOneStepCode]
        rw [show flashMemoryChannel.graph.Adj x.1 b.1 ↔ x.1.2 = b.1.1
          from flashGraph_adj_iff x.1 b.1]
        constructor
        · rintro ⟨w, hw⟩; rw [← hw]
        · intro hxb
          exact ⟨fun _ ↦ b.1.2, Prod.ext hxb rfl⟩
      simp only [Digraph.adjMatrix_apply, hadj]
  rw [hsub k ⟨u, Finset.mem_univ _⟩ ⟨v, Finset.mem_univ _⟩]
  exact hpos

end ConcreteWitness

end Papers.arxiv_2205_03731

end
