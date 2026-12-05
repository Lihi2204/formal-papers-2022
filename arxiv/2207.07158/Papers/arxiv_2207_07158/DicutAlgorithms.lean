module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghuvansh R. Saxena, Noah Singer, Madhu
   Sudan, Santhoshini Velusamy, "Streaming complexity of CSPs with randomly ordered
   constraints", arXiv:2207.07158, https://arxiv.org/abs/2207.07158, DOI:
   https://doi.org/10.1137/1.9781611977554.ch156. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import PaperLib.Combinatorics.Digraph.ObliviousDicut
public import Papers.arxiv_2207_07158.Analytics
public import Papers.arxiv_2207_07158.Models

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Streaming Approximation Algorithms for `Max-DICUT`

This module formalizes Section 2 (`files/02-dicut-alg.tex`) and the three positive headline
theorems of Section 1.2 (`main.tex:108–134`) of Saxena, Singer, Sudan, and Velusamy,
*"Streaming complexity of CSPs with randomly ordered constraints"* (`arXiv:2207.07158`), under
standard Lean axioms:

- **Oblivious `Max-DICUT` & additive snapshot approximation**: Lemma 2.3,
  Corollary 2.4, and the paper-specific subgraph density matrix
  `subDensityMatrix` (`M_{ℋ ⊆ 𝒢, t}`, `files/02-dicut-alg.tex:53`).
- **`O(log n)`-space single-pass random-order algorithm**:
  Algorithms 1 & 2 implemented as
  genuine single-pass streaming machines with explicit `O(log n)` bit-space bounds, Lemma 2.5,
  Theorem 2.1, and
  Theorem 1.1 (`\label{thm:intro-positive}`, `0.483`-approximation).
- **`O(log n)`-space two-pass adversarial-order algorithm**:
  genuine two-pass `Cslib.Streaming.MultiPass.Randomized` algorithm combining Waterman's Algorithm R
  reservoir sampling in Pass 1 with online endpoint degree tracking in Pass 2, Theorem 2.2, and
  Theorem 1.2 (`\label{thm:intro-2-pass}`, `0.483`-approximation).
- **`O(D^{3/2} √n log² n)`-space single-pass bounded-degree adversarial-order algorithm**:
  Algorithms 3 & 4 implemented as genuine single-pass streaming machines using
  explicit `GF(2^r)` `4`-wise independent hash families, Lemma 2.6, Theorem 2.3, and
  Theorem 1.3 (`\label{thm:intro-bounded-deg}`, `0.483`-approximation).
- **Non-degenerate joint non-vacuity witness** on the directed `3`-cycle and directed multi-edge
  graphs.
-/

public section
noncomputable section

namespace Papers.arxiv_2207_07158

open PaperLib
open scoped BigOperators ENNReal

/-! ### Feige–Jozeph Oblivious Rounding, Corollary 2.4, and Subgraph Density Matrix -/

section SnapshotEstimate

/-- A directed multigraph edge list `E : List (V × V)` is loopless if every edge has `u ≠ v`. -/
@[expose] def IsLoopless {V : Type*} (E : List (V × V)) : Prop :=
  ∀ e ∈ E, e.1 ≠ e.2

/-- Characterization of loopless directed edge lists. -/
lemma isLoopless_iff {V : Type*} (E : List (V × V)) :
    IsLoopless E ↔ ∀ e ∈ E, e.1 ≠ e.2 := Iff.rfl

/-- Two-sided `α`-approximation predicate `α * val_𝒢 ≤ est ≤ val_𝒢` (`main.tex:86, 91`). -/
@[expose] def IsDicutApprox {V : Type*} [Fintype V] [DecidableEq V] (α : ℝ) (E : List (V × V))
    (est : ℝ) : Prop :=
  α * (Dicut.maxDicutVal E : ℝ) ≤ est ∧ est ≤ (Dicut.maxDicutVal E : ℝ)

/-- Characterization of two-sided `α`-approximation to `Dicut.maxDicutVal`. -/
lemma isDicutApprox_iff {V : Type*} [Fintype V] [DecidableEq V] (α : ℝ) (E : List (V × V))
    (est : ℝ) :
    IsDicutApprox α E est ↔
      α * (Dicut.maxDicutVal E : ℝ) ≤ est ∧ est ≤ (Dicut.maxDicutVal E : ℝ) := Iff.rfl

/-- Permuting the edge stream of a directed graph preserves out-degrees, in-degrees, biases, density
matrices, and `maxDicutVal`. -/
lemma outDeg_of_perm {V : Type*} [DecidableEq V] {E E' : List (V × V)} (h : E'.Perm E) (v : V) :
    Dicut.outDeg E' v = Dicut.outDeg E v := by
  simpa [Dicut.outDeg_eq_length_filter] using (h.filter _).length_eq

/-- Permuting the edge stream preserves in-degrees. -/
lemma inDeg_of_perm {V : Type*} [DecidableEq V] {E E' : List (V × V)} (h : E'.Perm E) (v : V) :
    Dicut.inDeg E' v = Dicut.inDeg E v := by
  simpa [Dicut.inDeg_eq_length_filter] using (h.filter _).length_eq

/-- Permuting the edge stream preserves total degrees. -/
lemma totalDeg_of_perm {V : Type*} [DecidableEq V] {E E' : List (V × V)} (h : E'.Perm E) (v : V) :
    Dicut.totalDeg E' v = Dicut.totalDeg E v := by
  simp [Dicut.totalDeg_eq_add, outDeg_of_perm h, inDeg_of_perm h]

/-- Permuting the edge stream preserves every vertex bias. -/
lemma bias_of_perm {V : Type*} [DecidableEq V] {E E' : List (V × V)} (h : E'.Perm E) (v : V) :
    Dicut.bias E' v = Dicut.bias E v := by
  simp [Dicut.bias_eq_div, outDeg_of_perm h, inDeg_of_perm h]

/-- Permuting the edge stream preserves `densityMatrix`. -/
lemma densityMatrix_of_perm {V : Type*} [DecidableEq V] {E E' : List (V × V)} (h : E'.Perm E)
    {ℓ : ℕ} (t : Fin ℓ → ℝ) (ht : Dicut.IsBiasThresholds t) (i j : Fin ℓ) :
    Dicut.densityMatrix E' t ht i j = Dicut.densityMatrix E t ht i j := by
  have hpred : (fun e : V × V ↦ decide (Dicut.biasBucket t ht (Dicut.bias E' e.1) = i ∧
      Dicut.biasBucket t ht (Dicut.bias E' e.2) = j)) =
      (fun e : V × V ↦ decide (Dicut.biasBucket t ht (Dicut.bias E e.1) = i ∧
        Dicut.biasBucket t ht (Dicut.bias E e.2) = j)) := by
    funext e; simp [bias_of_perm h]
  simp only [Dicut.densityMatrix_eq_length_filter, hpred]
  exact (h.filter _).length_eq

/-- Permuting the edge stream preserves `maxDicutVal`. -/
lemma maxDicutVal_of_perm {V : Type*} [Fintype V] [DecidableEq V] {E E' : List (V × V)}
    (h : E'.Perm E) :
    Dicut.maxDicutVal E' = Dicut.maxDicutVal E := by
  have hcut : ∀ {A B : List (V × V)}, A.Perm B → ∀ L : V → Bool,
      Dicut.cutSize A L = Dicut.cutSize B L := by
    intro A B hp L; induction hp with
    | nil => rfl
    | cons x _ ih => simp only [Dicut.cutSize_cons, ih]
    | swap x y l => simp only [Dicut.cutSize_cons]; omega
    | trans _ _ ih1 ih2 => exact (ih1).trans ih2
  simp only [Dicut.maxDicutVal_eq_sup, hcut h]

/-- `permuteList E π` is a list permutation of `E`. -/
lemma permuteList_perm {α : Type*} (E : List α) (π : Equiv.Perm (Fin E.length)) :
    (permuteList E π).Perm E := by
  classical
  have heq : E = List.ofFn (fun i : Fin E.length ↦ E[i]) := List.ext_getElem (by simp) fun _ _ _ ↦
    by simp
  conv_rhs => rw [heq]
  rw [permuteList_eq_ofFn, List.perm_iff_count]
  intro a
  have hcount : ∀ f : Fin E.length → α,
      (List.ofFn f).count a = (Finset.univ.filter fun i : Fin E.length ↦ f i = a).card := by
    intro f
    classical
    have h1 : ∀ (n : ℕ) (g : Fin n → α),
        (List.ofFn g).count a = (Finset.univ.filter fun i : Fin n ↦ g i = a).card := by
      intro n
      induction n with
      | zero => intro g; simp
      | succ n ih =>
        intro g
        rw [List.ofFn_succ, List.count_cons, ih, Fin.card_filter_univ_succ']
        by_cases h0 : g 0 = a <;> simp [h0, add_comm]
    exact h1 E.length f
  classical
  rw [hcount, hcount, ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun i ↦ ⟨π i.1, i.2⟩
      invFun := fun j ↦ ⟨π.symm j.1, by simpa using j.2⟩
      left_inv := fun i ↦ Subtype.ext (π.symm_apply_apply i.1)
      right_inv := fun j ↦ Subtype.ext (π.apply_symm_apply j.1) }

/-- **Lemma 2.3** (`\label{lemma:fj}`, `files/02-dicut-alg.tex:23–25`; Feige and Jozeph,
Algorithmica 2015): there exist `α_FJ ∈ (0.483, 0.4899)`, `ℓ_FJ ∈ ℕ`, bias thresholds `t_FJ`, and
probabilities `p_FJ ∈ [0, 1]^{ℓ_FJ}` whose density-matrix estimator achieves an `α_FJ`-approximation
to `val_𝒢` for every loopless directed graph `𝒢`. -/
theorem feige_jozeph_lemma :
    ∃ (α : ℝ) (ℓ : ℕ) (t : Fin ℓ → ℝ) (ht : Dicut.IsBiasThresholds t) (p : Fin ℓ → ℝ),
      α ∈ Set.Ioo (483 / 1000 : ℝ) (4899 / 10000 : ℝ) ∧
        (∀ i : Fin ℓ, p i ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ {V : Type*} [Fintype V] [DecidableEq V] (E : List (V × V)),
          IsLoopless E →
          IsDicutApprox α E
            (∑ i : Fin ℓ, ∑ j : Fin ℓ,
              p i * (1 - p j) * (Dicut.densityMatrix E t ht i j : ℝ)) :=
  Dicut.exists_feigeJozeph_oblivious_dicut

/-- Output formula `∑_{i, j} p_FJ(i) (1 - p_FJ(j)) N(i, j) - (ε / 8) m` converting an approximate
density matrix `N` into a `Max-DICUT` value estimate (`files/02-dicut-alg.tex:33, 78, 165`). -/
def dicutSnapshotOutput (ε : ℝ) (m : ℕ) (N : Fin Dicut.fjBuckets → Fin Dicut.fjBuckets → ℝ) : ℝ :=
  (∑ i : Fin Dicut.fjBuckets, ∑ j : Fin Dicut.fjBuckets,
    Dicut.fjProbs i * (1 - Dicut.fjProbs j) * N i j) - (ε / 8) * (m : ℝ)

/-- **Corollary 2.4** (`\label{cor:alg_estimate}`, `files/02-dicut-alg.tex:32–51`): if every entry
`N i j` approximates `M_{𝒢, t_FJ}(i, j)` within additive error `ε' m` where
`ε' = ε / (8 ℓ_FJ²)`, then `dicutSnapshotOutput ε m N` is an `(α_FJ - ε)`-approximation to
`val_𝒢`. -/
theorem dicutSnapshotOutput_approx {V : Type*} [Fintype V] [DecidableEq V]
    (E : List (V × V)) (hE : IsLoopless E) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) Dicut.fjAlpha)
    (N : Fin Dicut.fjBuckets → Fin Dicut.fjBuckets → ℝ)
    (hN : ∀ i j : Fin Dicut.fjBuckets,
      let ε' : ℝ := ε / (8 * (Dicut.fjBuckets : ℝ) ^ 2)
      let Mij : ℝ := (Dicut.densityMatrix E Dicut.fjThresholds
        Dicut.fjThresholds_isBiasThresholds i j : ℝ)
      Mij - ε' * (E.length : ℝ) ≤ N i j ∧ N i j ≤ Mij + ε' * (E.length : ℝ)) :
    IsDicutApprox (Dicut.fjAlpha - ε) E (dicutSnapshotOutput ε E.length N) := by
  let ht := Dicut.fjThresholds_isBiasThresholds
  let ε' : ℝ := ε / (8 * (Dicut.fjBuckets : ℝ) ^ 2)
  let m : ℝ := E.length
  have hm_nn : 0 ≤ m := Nat.cast_nonneg _
  have hε'_nn : 0 ≤ ε' := div_nonneg hε.1.le (by positivity)
  have hfj := Dicut.feigeJozeph_oblivious_dicut E hE
  have hp01 : ∀ i j : Fin Dicut.fjBuckets,
      0 ≤ Dicut.fjProbs i * (1 - Dicut.fjProbs j) ∧
        Dicut.fjProbs i * (1 - Dicut.fjProbs j) ≤ 1 := fun i j ↦ by
    have hi := Dicut.fjProbs_mem_Icc i
    have hj := Dicut.fjProbs_mem_Icc j
    exact ⟨mul_nonneg hi.1 (sub_nonneg.mpr hj.2),
      (mul_le_of_le_one_right hi.1 (by linarith [hj.1])).trans hi.2⟩
  have herr_sum : (∑ i : Fin Dicut.fjBuckets, ∑ j : Fin Dicut.fjBuckets,
      Dicut.fjProbs i * (1 - Dicut.fjProbs j) * (ε' * m)) ≤ (ε / 8) * m := by
    calc ∑ i : Fin Dicut.fjBuckets, ∑ j : Fin Dicut.fjBuckets,
            Dicut.fjProbs i * (1 - Dicut.fjProbs j) * (ε' * m)
        ≤ ∑ _i : Fin Dicut.fjBuckets, ∑ _j : Fin Dicut.fjBuckets, ε' * m :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_of_le_one_left (mul_nonneg hε'_nn hm_nn) (hp01 i j).2
      _ = ((Dicut.fjBuckets : ℝ) ^ 2) * (ε' * m) := by simp [sq, mul_assoc]
      _ = (ε / 8) * m := by
          have hb : (Dicut.fjBuckets : ℝ) ≠ 0 := by norm_num [Dicut.fjBuckets_eq]
          dsimp [ε']; field_simp [hb]
  refine ⟨?_, ?_⟩
  · -- Lower bound: use `val_𝒢 ≥ m / 4`.
    have hlow :
        (∑ i, ∑ j, Dicut.fjProbs i * (1 - Dicut.fjProbs j) *
            (Dicut.densityMatrix E Dicut.fjThresholds ht i j : ℝ)) -
          (∑ i, ∑ j, Dicut.fjProbs i * (1 - Dicut.fjProbs j) * (ε' * m)) ≤
        ∑ i, ∑ j, Dicut.fjProbs i * (1 - Dicut.fjProbs j) * N i j := by
      simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
      exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (hN i j).1 (hp01 i j).1
    have hlen4 : m / 4 ≤ (Dicut.maxDicutVal E : ℝ) := Dicut.length_div_four_le_maxDicutVal E hE
    dsimp [dicutSnapshotOutput]
    change (Dicut.fjAlpha - ε) * (Dicut.maxDicutVal E : ℝ) ≤
      (∑ i, ∑ j, Dicut.fjProbs i * (1 - Dicut.fjProbs j) * N i j) - (ε / 8) * m
    have heps_val : (ε / 4) * m ≤ ε * (Dicut.maxDicutVal E : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlen4 hε.1.le; linarith
    have hfj1 : Dicut.fjAlpha * (Dicut.maxDicutVal E : ℝ) ≤ ∑ i, ∑ j, Dicut.fjProbs i * (1 -
      Dicut.fjProbs j) * (Dicut.densityMatrix E Dicut.fjThresholds ht i j : ℝ) := hfj.1
    have h1 : Dicut.fjAlpha * (Dicut.maxDicutVal E : ℝ) - (ε / 8) * m ≤
        ∑ i, ∑ j, Dicut.fjProbs i * (1 - Dicut.fjProbs j) * N i j := by
      have hdiff := sub_le_sub hfj1 herr_sum
      exact hdiff.trans hlow
    have hmul : (Dicut.fjAlpha - ε) * (Dicut.maxDicutVal E : ℝ) =
        Dicut.fjAlpha * (Dicut.maxDicutVal E : ℝ) - ε * (Dicut.maxDicutVal E : ℝ) := sub_mul _ _ _
    linarith
  · -- Upper bound.
    have hup : (∑ i, ∑ j, Dicut.fjProbs i * (1 - Dicut.fjProbs j) * N i j) ≤
        ∑ i, ∑ j, Dicut.fjProbs i * (1 - Dicut.fjProbs j) *
          ((Dicut.densityMatrix E Dicut.fjThresholds ht i j : ℝ) + ε' * m) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (hN i j).2 (hp01 i j).1
    simp_rw [mul_add, Finset.sum_add_distrib] at hup
    dsimp [dicutSnapshotOutput]
    change (∑ i, ∑ j, Dicut.fjProbs i * (1 - Dicut.fjProbs j) * N i j) - (ε / 8) * m ≤
      (Dicut.maxDicutVal E : ℝ)
    linarith [hfj.2, herr_sum, hup]

/-- Subgraph density matrix `M_{ℋ ⊆ 𝒢, t}(i, j)` counting edges of `H` whose endpoints belong to
bias buckets `(i, j)` measured with respect to the full graph `E` (`files/02-dicut-alg.tex:53`). -/
def subDensityMatrix {V : Type*} [DecidableEq V] (E H : List (V × V)) {ℓ : ℕ}
    (t : Fin ℓ → ℝ) (ht : Dicut.IsBiasThresholds t) (i j : Fin ℓ) : ℕ :=
  (H.filter fun e ↦
    decide (Dicut.biasBucket t ht (Dicut.bias E e.1) = i ∧
      Dicut.biasBucket t ht (Dicut.bias E e.2) = j)).length

/-- On `H = E`, `subDensityMatrix E E t ht` agrees with `Dicut.densityMatrix E t ht`. -/
@[simp]
lemma subDensityMatrix_self {V : Type*} [DecidableEq V] (E : List (V × V)) {ℓ : ℕ}
    (t : Fin ℓ → ℝ) (ht : Dicut.IsBiasThresholds t) :
    subDensityMatrix E E t ht = Dicut.densityMatrix E t ht := by
  funext i j; rw [subDensityMatrix, Dicut.densityMatrix_eq_length_filter]

/-- Filtered-length formula for `subDensityMatrix E H t ht i j`. -/
lemma subDensityMatrix_eq_length_filter {V : Type*} [DecidableEq V] (E H : List (V × V)) {ℓ : ℕ}
    (t : Fin ℓ → ℝ) (ht : Dicut.IsBiasThresholds t) (i j : Fin ℓ) :
    subDensityMatrix E H t ht i j =
      (H.filter fun e ↦
        decide (Dicut.biasBucket t ht (Dicut.bias E e.1) = i ∧
          Dicut.biasBucket t ht (Dicut.bias E e.2) = j)).length := by rfl

end SnapshotEstimate

/-! ### Section 2.1: `O(log n)` Single-Pass Random-Order Algorithm -/

section RandomOrderAlgorithm

/-- **Algorithm 2 (`Random-Order-Estimate-M_{𝒢, t}`)** (`\label{alg:rand-ord-alg}`,
`files/02-dicut-alg.tex:85–103`): stores the first `k` edges `H = σ.take k`, tracks global in- and
out-
degrees of `H`'s endpoints and the total edge count `m = |σ|`, and outputs
`N(i, j) = (m / k) * M_{H ⊆ 𝒢, t}(i, j)`. -/
def randOrderEstimate {V : Type*} [DecidableEq V] (σ : List (V × V)) {ℓ : ℕ}
    (t : Fin ℓ → ℝ) (ht : Dicut.IsBiasThresholds t) (k : ℕ) (i j : Fin ℓ) : ℝ :=
  ((σ.length : ℝ) / (k : ℝ)) * (subDensityMatrix σ (σ.take k) t ht i j : ℝ)

/-- Scaled-prefix characterization of `randOrderEstimate σ t ht k i j`. -/
lemma randOrderEstimate_eq_mul_subDensityMatrix {V : Type*} [DecidableEq V] (σ : List (V × V))
    {ℓ : ℕ} (t : Fin ℓ → ℝ) (ht : Dicut.IsBiasThresholds t) (k : ℕ) (i j : Fin ℓ) :
    randOrderEstimate σ t ht k i j =
      ((σ.length : ℝ) / (k : ℝ)) * (subDensityMatrix σ (σ.take k) t ht i j : ℝ) := by rfl

private lemma without_replacement_cond_bounds {m k : ℕ} (hkm : k ≤ m) (good : Fin m → Bool) :
    let T : ℕ := (Finset.univ.filter fun idx : Fin m ↦ good idx = true).card
    let D := Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin m))
    let X : Fin k → Equiv.Perm (Fin m) → Bool := fun s π ↦ good (π (Fin.castLE hkm s))
    (m > k → HasCondBernoulliUpper D X ((T : ℝ) / ((m - k : ℕ) : ℝ))) ∧
    (m > k → k ≤ T → HasCondBernoulliLower D X (((T - k : ℕ) : ℝ) / ((m - k : ℕ) : ℝ))) := by
  classical
  intro T D X
  -- For any `s : Fin k` and injective prefix `f : {i : Fin k // i < s} ↪ Fin m`, conditioned on
  -- `π` extending `f`, `π (castLE hkm s)` is uniform over `Finset.univ \ image f` of size `m - s`,
  -- containing `T - #{i < s | good (f i)}` good elements.
  have hfiber_ratio : ∀ (s : Fin k) (f : {i : Fin k // i < s} ↪ Fin m),
      let r : ℕ := (Finset.univ.filter fun i : {i : Fin k // i < s} ↦ good (f i) = true).card
      let F := Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦
        ∀ i : {i : Fin k // i < s}, π (Fin.castLE hkm i.1) = f i
      let F₁ := F.filter fun π ↦ good (π (Fin.castLE hkm s)) = true
      r ≤ T ∧ r ≤ s.val ∧
        (F₁.card : ℝ) * ((m - s.val : ℕ) : ℝ) = ((T - r : ℕ) : ℝ) * (F.card : ℝ) := by
    intro s f r F F₁
    let used : Finset (Fin m) := Finset.univ.map f
    have hused_card : used.card = s.val := by
      simp only [used, Finset.card_map, Finset.card_univ]
      exact Fintype.card_congr
        { toFun := fun i ↦ ⟨i.1.val, i.2⟩
          invFun := fun j ↦ ⟨⟨j.val, lt_trans j.isLt s.isLt⟩, j.isLt⟩
          left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
          right_inv := fun _ ↦ Fin.ext rfl } |>.trans (Fintype.card_fin s.val)
    let rem : Finset (Fin m) := Finset.univ \ used
    have hrem_card : rem.card = m - s.val := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hused_card]
    have hr_eq : (used.filter fun x ↦ good x = true).card = r := by
      dsimp only [r]; rw [← Fintype.card_coe, ← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun x ↦
            ⟨Classical.choose (Finset.mem_map.mp (Finset.mem_filter.mp x.2).1),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have hsp :=
                  (Classical.choose_spec (Finset.mem_map.mp (Finset.mem_filter.mp x.2).1)).2
                rw [hsp]; exact (Finset.mem_filter.mp x.2).2⟩⟩
          invFun := fun i ↦ ⟨f i.1, Finset.mem_filter.mpr
            ⟨Finset.mem_map.mpr ⟨i.1, Finset.mem_univ _, rfl⟩,
              (Finset.mem_filter.mp i.2).2⟩⟩
          left_inv := fun x ↦ Subtype.ext
            (Classical.choose_spec (Finset.mem_map.mp (Finset.mem_filter.mp x.2).1)).2
          right_inv := fun i ↦ Subtype.ext (f.injective
            (Classical.choose_spec (Finset.mem_map.mp
              (Finset.mem_map.mpr ⟨i.1, Finset.mem_univ _, rfl⟩))).2) }
    have hrT : r ≤ T := by
      rw [← hr_eq]
      exact Finset.card_le_card fun x hx ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    have hrs : r ≤ s.val := by
      rw [← hr_eq, ← hused_card]; exact Finset.card_filter_le _ _
    have hgood_rem : (rem.filter fun x ↦ good x = true).card = T - r := by
      have hpart : (rem.filter fun x ↦ good x = true).card +
          (used.filter fun x ↦ good x = true).card = T := by
        rw [← Finset.card_union_of_disjoint
          (Finset.disjoint_filter_filter Finset.sdiff_disjoint)]
        congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
          Finset.mem_univ, true_and]; tauto
      rw [hr_eq] at hpart; omega
    -- All `y ∈ rem` have equal fiber size in `F` via transposition `swap y y'`.
    have hfiber_eq : ∀ y₁ ∈ rem, ∀ y₂ ∈ rem,
        (F.filter fun π ↦ π (Fin.castLE hkm s) = y₁).card =
          (F.filter fun π ↦ π (Fin.castLE hkm s) = y₂).card := fun y₁ hy₁ y₂ hy₂ ↦ by
      have hny₁ : ∀ i : {i : Fin k // i < s}, f i ≠ y₁ := fun i hEq ↦
        (Finset.mem_sdiff.mp hy₁).2 (hEq ▸ Finset.mem_map_of_mem f (Finset.mem_univ i))
      have hny₂ : ∀ i : {i : Fin k // i < s}, f i ≠ y₂ := fun i hEq ↦
        (Finset.mem_sdiff.mp hy₂).2 (hEq ▸ Finset.mem_map_of_mem f (Finset.mem_univ i))
      let sw := Equiv.swap y₁ y₂
      rw [← Fintype.card_coe, ← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun ⟨π, hπ⟩ ↦ ⟨π.trans sw, by
            have ⟨hF, hs⟩ := Finset.mem_filter.mp hπ
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩, ?_⟩
            · have hi := (Finset.mem_filter.mp hF).2 i
              simp only [Equiv.trans_apply, hi]
              exact Equiv.swap_apply_of_ne_of_ne (hny₁ i) (hny₂ i)
            · simp [sw, hs]⟩
          invFun := fun ⟨π, hπ⟩ ↦ ⟨π.trans sw, by
            have ⟨hF, hs⟩ := Finset.mem_filter.mp hπ
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩, ?_⟩
            · have hi := (Finset.mem_filter.mp hF).2 i
              simp only [Equiv.trans_apply, hi]
              exact Equiv.swap_apply_of_ne_of_ne (hny₁ i) (hny₂ i)
            · simp [sw, hs]⟩
          left_inv := fun ⟨π, _⟩ ↦ Subtype.ext (Equiv.ext fun x ↦ by simp [sw])
          right_inv := fun ⟨π, _⟩ ↦ Subtype.ext (Equiv.ext fun x ↦ by simp [sw]) }
    have hmaps : ∀ π ∈ F, π (Fin.castLE hkm s) ∈ rem := fun π hπ ↦ by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [used, Finset.mem_map, Finset.mem_univ, true_and, not_exists]
      intro i hEq
      have hi := (Finset.mem_filter.mp hπ).2 i
      have hinj := Fin.castLE_injective hkm (π.injective (hi.trans hEq))
      exact i.2.ne hinj
    have hrem_ne : rem.Nonempty := Finset.card_pos.mp (by
      rw [hrem_card]; have := s.isLt; omega)
    obtain ⟨y₀, hy₀⟩ := hrem_ne
    let c₀ := (F.filter fun π ↦ π (Fin.castLE hkm s) = y₀).card
    have hF_card : F.card = rem.card * c₀ := by
      rw [Finset.card_eq_sum_card_fiberwise hmaps,
        Finset.sum_congr rfl fun y hy ↦ hfiber_eq y hy y₀ hy₀, Finset.sum_const, smul_eq_mul]
    have hF₁_card : F₁.card = (rem.filter fun x ↦ good x = true).card * c₀ := by
      have hmaps₁ : ∀ π ∈ F₁, π (Fin.castLE hkm s) ∈ rem.filter (fun x ↦ good x = true) :=
        fun π hπ ↦ Finset.mem_filter.mpr ⟨hmaps π (Finset.mem_filter.mp hπ).1,
          (Finset.mem_filter.mp hπ).2⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps₁]
      have hcongr : ∀ y ∈ rem.filter (fun x ↦ good x = true),
          (F₁.filter fun π ↦ π (Fin.castLE hkm s) = y).card = c₀ := fun y hy ↦ by
        have hfeq : F₁.filter (fun π ↦ π (Fin.castLE hkm s) = y) =
            F.filter (fun π ↦ π (Fin.castLE hkm s) = y) := by
          ext π; simp only [F₁, Finset.mem_filter]
          exact ⟨fun ⟨⟨hF, _⟩, hy'⟩ ↦ ⟨hF, hy'⟩,
            fun ⟨hF, hy'⟩ ↦ ⟨⟨hF, hy' ▸ (Finset.mem_filter.mp hy).2⟩, hy'⟩⟩
        rw [hfeq]; exact hfiber_eq y (Finset.mem_filter.mp hy).1 y₀ hy₀
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
    refine ⟨hrT, hrs, ?_⟩
    rw [hF_card, hF₁_card, hrem_card, hgood_rem]
    push_cast; ring
  have hsum_split : ∀ (s : Fin k) (pref : {i : Fin k // i < s} → Bool) (q : ℝ)
      (hq : ∀ f : {i : Fin k // i < s} ↪ Fin m,
        (∀ i, good (f i) = pref i) →
        let r := (Finset.univ.filter fun i : {i : Fin k // i < s} ↦ good (f i) = true).card
        ((T - r : ℕ) : ℝ) / ((m - s.val : ℕ) : ℝ) ≤ q),
      (∑ π ∈ Finset.univ.filter (fun π ↦ (∀ i : {i : Fin k // i < s}, X i.1 π = pref i) ∧
          X s π = true), (D π).toReal) ≤
      q * ∑ π ∈ Finset.univ.filter (fun π ↦ ∀ i : {i : Fin k // i < s}, X i.1 π = pref i),
        (D π).toReal := by
    intro s pref q hq
    let embOf (π : Equiv.Perm (Fin m)) : {i : Fin k // i < s} ↪ Fin m :=
      ⟨fun i ↦ π (Fin.castLE hkm i.1), fun i₁ i₂ h ↦
        Subtype.ext (Fin.castLE_injective hkm (π.injective h))⟩
    let S := Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦
      ∀ i : {i : Fin k // i < s}, X i.1 π = pref i
    let S₁ := Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦
      (∀ i : {i : Fin k // i < s}, X i.1 π = pref i) ∧ X s π = true
    let validF := Finset.univ.filter fun f : {i : Fin k // i < s} ↪ Fin m ↦
      ∀ i, good (f i) = pref i
    have hD_const : ∀ A : Finset (Equiv.Perm (Fin m)),
        ∑ π ∈ A, (D π).toReal = (A.card : ℝ) * (Nat.factorial m : ℝ)⁻¹ := fun A ↦ by
      simp [D, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_perm, Fintype.card_fin]
    rw [hD_const S₁, hD_const S, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hS_part : S.card = ∑ f ∈ validF,
        (Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦ embOf π = f).card := by
      exact (Finset.card_eq_sum_card_fiberwise (s := S) (f := embOf) (t := validF)
        (fun π hπ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2⟩)).trans
        (Finset.sum_congr rfl fun f hf ↦ congrArg Finset.card <| by
          ext π; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun i ↦ by
            have he := congrArg (fun g : {i : Fin k // i < s} ↪ Fin m ↦ g i) h
            dsimp only [X]; rw [show π (Fin.castLE hkm i.1) = f i from he]
            exact (Finset.mem_filter.mp hf).2 i, h⟩⟩)
    have hS₁_part : S₁.card = ∑ f ∈ validF,
        ((Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦ embOf π = f).filter
          (fun π ↦ X s π = true)).card := by
      exact (Finset.card_eq_sum_card_fiberwise (s := S₁) (f := embOf) (t := validF)
        (fun π hπ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2.1⟩)).trans
        (Finset.sum_congr rfl fun f hf ↦ congrArg Finset.card <| by
          ext π; simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨⟨_, hX⟩, he⟩ ↦ ⟨he, hX⟩, fun ⟨he, hX⟩ ↦ ⟨⟨fun i ↦ by
            have h1 := congrArg (fun g : {i : Fin k // i < s} ↪ Fin m ↦ g i) he
            dsimp only [X]; rw [show π (Fin.castLE hkm i.1) = f i from h1]
            exact (Finset.mem_filter.mp hf).2 i, hX⟩, he⟩⟩)
    rw [hS₁_part, hS_part, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun f hf ↦ ?_
    obtain ⟨_, _, hrat⟩ := hfiber_ratio s f
    have hms_pos : (0 : ℝ) < ((m - s.val : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by have := s.isLt; omega)
    have hfeq : (Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦ embOf π = f) =
        Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
          ∀ i : {i : Fin k // i < s}, π (Fin.castLE hkm i.1) = f i) := by
      ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, DFunLike.ext_iff]; rfl
    rw [hfeq]
    have hdiv : (((Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦
          ∀ i : {i : Fin k // i < s}, π (Fin.castLE hkm i.1) = f i).filter
            (fun π ↦ X s π = true)).card : ℝ) =
        (((T - (Finset.univ.filter fun i : {i : Fin k // i < s} ↦
          good (f i) = true).card : ℕ) : ℝ) / ((m - s.val : ℕ) : ℝ)) *
        ((Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦
          ∀ i : {i : Fin k // i < s}, π (Fin.castLE hkm i.1) = f i).card : ℝ) := by
      rw [div_mul_eq_mul_div, eq_div_iff hms_pos.ne']; exact hrat
    rw [hdiv]
    exact mul_le_mul_of_nonneg_right (hq f (Finset.mem_filter.mp hf).2) (Nat.cast_nonneg _)
  refine ⟨fun hmk s pref ↦ hsum_split s pref ((T : ℝ) / ((m - k : ℕ) : ℝ)) fun f _ ↦ ?_, fun hmk
    hkT s pref ↦ ?_⟩
  · dsimp only
    set r := (Finset.univ.filter fun i : {i : Fin k // i < s} ↦ good (f i) = true).card
    have hmk_pos : (0 : ℝ) < ((m - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hms_ge : ((m - k : ℕ) : ℝ) ≤ ((m - s.val : ℕ) : ℝ) := by
      exact_mod_cast (show m - k ≤ m - s.val by have := s.isLt; omega)
    have hTr_le : ((T - r : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.sub_le T r
    calc ((T - r : ℕ) : ℝ) / ((m - s.val : ℕ) : ℝ)
        ≤ (T : ℝ) / ((m - s.val : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hTr_le (by linarith)
      _ ≤ (T : ℝ) / ((m - k : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg T) hmk_pos hms_ge
  · -- Lower bound by identical fiber decomposition.
    let embOf (π : Equiv.Perm (Fin m)) : {i : Fin k // i < s} ↪ Fin m :=
      ⟨fun i ↦ π (Fin.castLE hkm i.1), fun i₁ i₂ h ↦
        Subtype.ext (Fin.castLE_injective hkm (π.injective h))⟩
    let S := Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦
      ∀ i : {i : Fin k // i < s}, X i.1 π = pref i
    let S₁ := Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦
      (∀ i : {i : Fin k // i < s}, X i.1 π = pref i) ∧ X s π = true
    let validF := Finset.univ.filter fun f : {i : Fin k // i < s} ↪ Fin m ↦
      ∀ i, good (f i) = pref i
    have hD_const : ∀ A : Finset (Equiv.Perm (Fin m)),
        ∑ π ∈ A, (D π).toReal = (A.card : ℝ) * (Nat.factorial m : ℝ)⁻¹ := fun A ↦ by
      simp [D, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_perm, Fintype.card_fin]
    rw [hD_const S₁, hD_const S, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hS_part : S.card = ∑ f ∈ validF,
        (Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦ embOf π = f).card := by
      exact (Finset.card_eq_sum_card_fiberwise (s := S) (f := embOf) (t := validF)
        (fun π hπ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2⟩)).trans
        (Finset.sum_congr rfl fun f hf ↦ congrArg Finset.card <| by
          ext π; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun i ↦ by
            have he := congrArg (fun g : {i : Fin k // i < s} ↪ Fin m ↦ g i) h
            dsimp only [X]; rw [show π (Fin.castLE hkm i.1) = f i from he]
            exact (Finset.mem_filter.mp hf).2 i, h⟩⟩)
    have hS₁_part : S₁.card = ∑ f ∈ validF,
        ((Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦ embOf π = f).filter
          (fun π ↦ X s π = true)).card := by
      exact (Finset.card_eq_sum_card_fiberwise (s := S₁) (f := embOf) (t := validF)
        (fun π hπ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2.1⟩)).trans
        (Finset.sum_congr rfl fun f hf ↦ congrArg Finset.card <| by
          ext π; simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨⟨_, hX⟩, he⟩ ↦ ⟨he, hX⟩, fun ⟨he, hX⟩ ↦ ⟨⟨fun i ↦ by
            have h1 := congrArg (fun g : {i : Fin k // i < s} ↪ Fin m ↦ g i) he
            dsimp only [X]; rw [show π (Fin.castLE hkm i.1) = f i from h1]
            exact (Finset.mem_filter.mp hf).2 i, hX⟩, he⟩⟩)
    rw [hS₁_part, hS_part, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun f _ ↦ ?_
    obtain ⟨_, hrs, hrat⟩ := hfiber_ratio s f
    have hms_pos : (0 : ℝ) < ((m - s.val : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by have := s.isLt; omega)
    have hmk_pos : (0 : ℝ) < ((m - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfeq : (Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦ embOf π = f) =
        Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
          ∀ i : {i : Fin k // i < s}, π (Fin.castLE hkm i.1) = f i) := by
      ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, DFunLike.ext_iff]; rfl
    rw [hfeq]
    have hdiv : (((Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦
          ∀ i : {i : Fin k // i < s}, π (Fin.castLE hkm i.1) = f i).filter
            (fun π ↦ X s π = true)).card : ℝ) =
        (((T - (Finset.univ.filter fun i : {i : Fin k // i < s} ↦
          good (f i) = true).card : ℕ) : ℝ) / ((m - s.val : ℕ) : ℝ)) *
        ((Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦
          ∀ i : {i : Fin k // i < s}, π (Fin.castLE hkm i.1) = f i).card : ℝ) := by
      rw [div_mul_eq_mul_div, eq_div_iff hms_pos.ne']; exact hrat
    rw [hdiv]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hTm : T ≤ m := (Finset.card_filter_le _ _).trans_eq (by simp)
    have hs_lt : s.val < k := s.isLt
    rw [div_le_div_iff₀ hmk_pos hms_pos]
    set r := (Finset.univ.filter fun i : {i : Fin k // i < s} ↦ good (f i) = true).card
    rw [Nat.cast_sub hkT, Nat.cast_sub (by omega : k ≤ m),
      Nat.cast_sub (by omega : r ≤ T), Nat.cast_sub (by omega : s.val ≤ m)]
    have hsr : (r : ℝ) ≤ (s.val : ℝ) := by exact_mod_cast hrs
    have hsk : (s.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast hs_lt.le
    have hTmr : (T : ℝ) ≤ (m : ℝ) := by exact_mod_cast hTm
    have hkmr : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
    linarith [mul_nonneg (sub_nonneg.mpr hTmr) (sub_nonneg.mpr hsk),
      mul_nonneg (sub_nonneg.mpr hkmr) (sub_nonneg.mpr hsr)]

/-- Concrete sample-size parameter `k` and threshold `m₀` for Lemma 2.5. -/
def randOrderParams (ℓ : ℕ) (ε' : ℝ) : ℕ × ℕ :=
  let k : ℕ := max 1 ⌈(8 * (1 + ε' / 2) / ε' ^ 2) * Real.log (6 * (ℓ : ℝ) ^ 2 + 1)⌉₊
  let m₀ : ℕ := max (2 * k + 1) (⌈((2 + ε') / ε') * (k : ℝ)⌉₊ + 1)
  (k, m₀)

/-- **Lemma 2.5** (`\label{lemma:rand-ord-alg-correctness}`, `files/02-dicut-alg.tex:107–123`):
for every admissible bias threshold vector `t : Fin ℓ → ℝ` and `ε' > 0`, there exist `k, m₀ ∈ ℕ`
(with `1 ≤ k ≤ m₀`) such that for every directed graph `E` with `m = |E| ≥ m₀`, with probability
at least `2 / 3` over a uniformly random edge permutation `π ∈ S_m`, every entry `N(i, j)` of
Algorithm 2 lies within `± ε' m` of `M_{𝒢, t}(i, j)`. -/
theorem randOrderEstimate_correctness {ℓ : ℕ} (t : Fin ℓ → ℝ) (ht : Dicut.IsBiasThresholds t)
    {ε' : ℝ} (hε' : 0 < ε') :
    let km := randOrderParams ℓ ε'
    1 ≤ km.1 ∧ km.1 ≤ km.2 ∧
      ∀ {V : Type*} [DecidableEq V] (E : List (V × V)), km.2 ≤ E.length →
        (2 / 3 : ℝ) ≤
          ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin E.length) ↦
              ∀ i j : Fin ℓ,
                (Dicut.densityMatrix E t ht i j : ℝ) - ε' * (E.length : ℝ) ≤
                  randOrderEstimate (permuteList E π) t ht km.1 i j ∧
                randOrderEstimate (permuteList E π) t ht km.1 i j ≤
                  (Dicut.densityMatrix E t ht i j : ℝ) + ε' * (E.length : ℝ)),
            ((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin E.length))) π).toReal := by
  classical
  intro km
  let k : ℕ := km.1
  let m₀ : ℕ := km.2
  have hk_pos : 1 ≤ k := le_max_left 1 _
  have hkm₀ : k < m₀ := by
    have h2 : 2 * k + 1 ≤ m₀ := le_max_left _ _
    omega
  refine ⟨hk_pos, hkm₀.le, ?_⟩
  intro V _ E hm
  set m : ℕ := E.length
  have hkm : k < m := lt_of_lt_of_le hkm₀ hm
  have h2k : 2 * k ≤ m := by
    have hle : 2 * k + 1 ≤ m₀ := le_max_left _ _
    omega
  have hratio_m : ((2 + ε') / ε') * (k : ℝ) ≤ (m : ℝ) := by
    have hceil : ⌈((2 + ε') / ε') * (k : ℝ)⌉₊ ≤ m := by
      have hle : ⌈((2 + ε') / ε') * (k : ℝ)⌉₊ + 1 ≤ m₀ := le_max_right _ _
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmk_real : (0 : ℝ) < ((m - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_eps_m : (k : ℝ) ≤ (ε' / (2 + ε')) * (m : ℝ) := by
    have h2e : 0 < 2 + ε' := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ h2e]
    have h := (div_le_iff₀ hε').mp (show (2 + ε') * (k : ℝ) / ε' ≤ m by
      simpa [div_mul_eq_mul_div] using hratio_m)
    linarith [mul_comm (2 + ε') (k : ℝ)]
  have hk_cross : (k : ℝ) * (m : ℝ) ≤ (ε' / 2) * (m : ℝ) * ((m - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hkm.le]
    have h2e : 0 < 2 + ε' := by linarith
    have h1 : (2 + ε') * (k : ℝ) ≤ ε' * (m : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hk_eps_m h2e.le
      rwa [← mul_assoc, mul_div_cancel₀ ε' h2e.ne'] at h
    nlinarith
  let D := Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin m))
  -- Single-entry tail bound: failure probability at `(i, j)` is at most `2 * exp(-c * k)`.
  let rate : ℝ := ε' ^ 2 / (8 * (1 + ε' / 2))
  have hpair_bad : ∀ i j : Fin ℓ,
      (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
          ¬ ((Dicut.densityMatrix E t ht i j : ℝ) - ε' * (m : ℝ) ≤
              randOrderEstimate (permuteList E π) t ht k i j ∧
            randOrderEstimate (permuteList E π) t ht k i j ≤
              (Dicut.densityMatrix E t ht i j : ℝ) + ε' * (m : ℝ))),
        (D π).toReal) ≤ 2 * Real.exp (-(rate * (k : ℝ))) := fun i j ↦ by
    let good : Fin m → Bool := fun idx ↦
      decide (Dicut.biasBucket t ht (Dicut.bias E E[idx].1) = i ∧
        Dicut.biasBucket t ht (Dicut.bias E E[idx].2) = j)
    let T : ℕ := (Finset.univ.filter fun idx : Fin m ↦ good idx = true).card
    have hT_eq : T = Dicut.densityMatrix E t ht i j := by
      have haux : ∀ (L : List (V × V)) (p : V × V → Bool),
          (Finset.univ.filter fun idx : Fin L.length ↦ p L[idx] = true).card =
            (L.filter p).length := by
        intro L p
        induction L with
        | nil => simp
        | cons a tl ih =>
          rw [List.filter_cons]
          have hcard : (Finset.univ.filter fun idx : Fin (tl.length + 1) ↦
              p (a :: tl)[idx.val] = true).card =
              (if p a = true then 1 else 0) +
              (Finset.univ.filter fun idx : Fin tl.length ↦ p tl[idx.val] = true).card := by
            rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]; rfl
          change (Finset.univ.filter fun idx : Fin (tl.length + 1) ↦
            p (a :: tl)[idx.val] = true).card = _
          rw [hcard]; simp only [← Fin.getElem_fin]; rw [ih]
          by_cases ha : p a = true <;> simp [ha, add_comm]
      exact (haux E _).trans (Dicut.densityMatrix_eq_length_filter E t ht i j).symm
    let X : Fin k → Equiv.Perm (Fin m) → Bool := fun s π ↦ good (π (Fin.castLE hkm.le s))
    have hX_eq : ∀ π : Equiv.Perm (Fin m),
        subDensityMatrix (permuteList E π) ((permuteList E π).take k) t ht i j =
          bernoulliSum X π := fun π ↦ by
      have hperm := permuteList_perm E π
      have htake : (permuteList E π).take k =
          List.ofFn (fun s : Fin k ↦ E[π (Fin.castLE hkm.le s)]) := by
        refine List.ext_getElem (by simp [hkm.le, m]) fun r h1 h2 ↦ by simp
      have hbias_eq : ∀ e : V × V,
          decide (Dicut.biasBucket t ht (Dicut.bias (permuteList E π) e.1) = i ∧
            Dicut.biasBucket t ht (Dicut.bias (permuteList E π) e.2) = j) =
          decide (Dicut.biasBucket t ht (Dicut.bias E e.1) = i ∧
            Dicut.biasBucket t ht (Dicut.bias E e.2) = j) := fun e ↦ by
        simp [bias_of_perm hperm]
      simp only [subDensityMatrix, hbias_eq, htake, bernoulliSum_eq_card]
      have hofFn : ∀ (r : ℕ) (g : Fin r → V × V) (p : V × V → Bool),
          ((List.ofFn g).filter p).length =
            (Finset.univ.filter fun s : Fin r ↦ p (g s) = true).card := by
        intro r
        induction r with
        | zero => intro g p; simp
        | succ r ih =>
          intro g p
          rw [List.ofFn_succ, List.filter_cons]
          have hcard : (Finset.univ.filter fun s : Fin (r + 1) ↦ p (g s) = true).card =
              (if p (g 0) = true then 1 else 0) +
              (Finset.univ.filter fun s : Fin r ↦ p (g s.succ) = true).card := by
            rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]
          rw [hcard, ← ih]
          by_cases hp : p (g 0) = true <;> simp [hp, add_comm]
      exact hofFn k _ _
    have hrand_eq : ∀ π : Equiv.Perm (Fin m),
        randOrderEstimate (permuteList E π) t ht k i j =
          ((m : ℝ) / (k : ℝ)) * (bernoulliSum X π : ℝ) := fun π ↦ by
      simp [randOrderEstimate, hX_eq, m]
    have hTm : T ≤ m := (Finset.card_filter_le _ _).trans_eq (by simp)
    obtain ⟨hcond_up, hcond_lo⟩ := without_replacement_cond_bounds hkm.le good
    let badUp := Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦
      (T : ℝ) * (k : ℝ) / (m : ℝ) + ε' * (k : ℝ) < (bernoulliSum X π : ℝ)
    let badLo := Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦
      (bernoulliSum X π : ℝ) < (T : ℝ) * (k : ℝ) / (m : ℝ) - ε' * (k : ℝ)
    have hsub_bad :
        (Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦
          ¬ ((Dicut.densityMatrix E t ht i j : ℝ) - ε' * (m : ℝ) ≤
              randOrderEstimate (permuteList E π) t ht k i j ∧
            randOrderEstimate (permuteList E π) t ht k i j ≤
              (Dicut.densityMatrix E t ht i j : ℝ) + ε' * (m : ℝ))) ⊆
        badUp ∪ badLo := by
      intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hT_eq, hrand_eq,
        Finset.mem_union, badUp, badLo, not_and_or, not_le] at hπ ⊢
      rcases hπ with hlo | hhi
      · right
        have h := mul_lt_mul_of_pos_left hlo (div_pos hk_real hm_real)
        field_simp [hk_real.ne', hm_real.ne'] at h ⊢; linarith
      · left
        have h := mul_lt_mul_of_pos_left hhi (div_pos hk_real hm_real)
        field_simp [hk_real.ne', hm_real.ne'] at h ⊢; linarith
    -- Upper tail `≤ exp(-rate * k)`.
    have hup_le : (∑ π ∈ badUp, (D π).toReal) ≤ Real.exp (-(rate * (k : ℝ))) := by
      by_cases hT0 : T = 0
      · have hempty : badUp = ∅ := by
          ext π; simp only [badUp, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, not_lt]
          have h0 : bernoulliSum X π = 0 := by
            rw [bernoulliSum_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro s _ hs
            have : 0 < T := Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
            omega
          rw [h0, hT0]
          simp only [CharP.cast_eq_zero, zero_mul, zero_div, zero_add, ge_iff_le]
          positivity
        rw [hempty, Finset.sum_empty]; exact (Real.exp_pos _).le
      · by_cases hTbig : m - k ≤ T
        · have hempty : badUp = ∅ := by
            ext π; simp only [badUp, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false, not_lt]
            have hle_k : (bernoulliSum X π : ℝ) ≤ k := by
              exact_mod_cast (bernoulliSum_eq_card X π ▸ (Finset.card_filter_le _ _).trans_eq (by
                simp))
            have hTge : (m : ℝ) - (k : ℝ) ≤ (T : ℝ) := by
              have : ((m - k : ℕ) : ℝ) ≤ T := by exact_mod_cast hTbig
              rwa [Nat.cast_sub hkm.le] at this
            have hk_le_em : (k : ℝ) ≤ ε' * (m : ℝ) := by
              have hle1 : ε' / (2 + ε') ≤ ε' := div_le_self hε'.le (by linarith)
              exact hk_eps_m.trans (mul_le_mul_of_nonneg_right hle1 hm_real.le)
            have hgoal : (k : ℝ) ≤ (T : ℝ) * (k : ℝ) / (m : ℝ) + ε' * (k : ℝ) := by
              field_simp [hm_real.ne']
              nlinarith
            exact hle_k.trans hgoal
          rw [hempty, Finset.sum_empty]; exact (Real.exp_pos _).le
        · push Not at hTbig
          let p : ℝ := (T : ℝ) / ((m - k : ℕ) : ℝ)
          have hp : p ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT0)) hmk_real,
              (div_lt_one hmk_real).mpr (by exact_mod_cast hTbig)⟩
          let Δ : ℝ := (ε' / 2) * (k : ℝ)
          have hΔ : 0 < Δ := by positivity
          have hμΔ : (k : ℝ) * p + Δ ≤ (T : ℝ) * (k : ℝ) / (m : ℝ) + ε' * (k : ℝ) := by
            have hdiff : (k : ℝ) * p - (T : ℝ) * (k : ℝ) / (m : ℝ) ≤ Δ := by
              dsimp [p, Δ]
              field_simp [hmk_real.ne', hm_real.ne']
              have hT_le_m : (T : ℝ) ≤ (m : ℝ) := by exact_mod_cast hTm
              rw [Nat.cast_sub hkm.le]; have hkc2 := hk_cross; rw [Nat.cast_sub hkm.le] at hkc2;
                have _ := mul_le_mul_of_nonneg_right hkc2 hk_real.le
              have hkc := mul_le_mul_of_nonneg_right hk_cross hk_real.le
              have hTm_mul : (T : ℝ) * (k : ℝ) ^ 2 ≤ (m : ℝ) * (k : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_right hT_le_m (sq_nonneg _)
              nlinarith
            dsimp [Δ] at hdiff ⊢; linarith
          have hsub : badUp ⊆ Finset.univ.filter
              (fun π ↦ (k : ℝ) * p + Δ ≤ (bernoulliSum X π : ℝ)) := fun π hπ ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hμΔ.trans (Finset.mem_filter.mp hπ).2.le⟩
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun _ _ _ ↦ ENNReal.toReal_nonneg)).trans ?_
          refine (adaptive_bernoulli_upper_tail D hp (hcond_up hkm) hΔ).trans
            (Real.exp_le_exp.mpr ?_)
          rw [neg_le_neg_iff]
          have hp_le1 : p ≤ 1 := hp.2.le
          have hden : 2 * ((k : ℝ) * p + Δ) ≤ 2 * (k : ℝ) * (1 + ε' / 2) := by
            dsimp [Δ]; nlinarith
          have hden_pos : 0 < 2 * ((k : ℝ) * p + Δ) := by positivity
          calc rate * (k : ℝ)
              = Δ ^ 2 / (2 * (k : ℝ) * (1 + ε' / 2)) := by
                dsimp [rate, Δ]; field_simp [hk_real.ne', (show (0 : ℝ) < 1 +
                  ε' / 2 by linarith).ne']
                ring
            _ ≤ Δ ^ 2 / (2 * ((k : ℝ) * p + Δ)) :=
                div_le_div_of_nonneg_left (sq_nonneg Δ) hden_pos hden
    -- Lower tail `≤ exp(-rate * k)`.
    have hlo_le : (∑ π ∈ badLo, (D π).toReal) ≤ Real.exp (-(rate * (k : ℝ))) := by
      by_cases hTle : T ≤ k
      · have hempty : badLo = ∅ := by
          ext π; simp only [badLo, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, not_lt]
          have hT_le_k : (T : ℝ) ≤ (k : ℝ) := by exact_mod_cast hTle
          have hk_le_em : (k : ℝ) ≤ ε' * (m : ℝ) :=
            hk_eps_m.trans (mul_le_mul_of_nonneg_right
              (div_le_self hε'.le (by linarith)) hm_real.le)
          have hneg : (T : ℝ) * (k : ℝ) / (m : ℝ) - ε' * (k : ℝ) ≤ 0 := by
            rw [sub_nonpos, div_le_iff₀ hm_real]
            calc (T : ℝ) * (k : ℝ) ≤ (k : ℝ) * (k : ℝ) :=
                  mul_le_mul_of_nonneg_right hT_le_k hk_real.le
              _ ≤ (ε' * (m : ℝ)) * (k : ℝ) :=
                  mul_le_mul_of_nonneg_right hk_le_em hk_real.le
              _ = ε' * (k : ℝ) * (m : ℝ) := by ring
          exact hneg.trans (Nat.cast_nonneg _)
        rw [hempty, Finset.sum_empty]; exact (Real.exp_pos _).le
      · by_cases hTm_eq : T = m
        · have hempty : badLo = ∅ := by
            ext π; simp only [badLo, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false, not_lt]
            have hall : ∀ idx : Fin m, good idx = true := by
              have huniv : Finset.univ.filter (fun idx : Fin m ↦ good idx = true) = Finset.univ :=
                Finset.eq_univ_of_card _ (by simpa [T] using hTm_eq)
              intro idx; have hm : idx ∈ Finset.univ.filter (fun i : Fin m ↦ good i = true) := by
                rw [huniv]; exact Finset.mem_univ idx
              exact (Finset.mem_filter.mp hm).2
            have hk_eq : bernoulliSum X π = k := by simp [bernoulliSum_eq_card, X, hall]
            rw [hk_eq, hTm_eq, mul_div_cancel_left₀ _ hm_real.ne']
            linarith [mul_pos hε' hk_real]
          rw [hempty, Finset.sum_empty]; exact (Real.exp_pos _).le
        · push Not at hTle
          have hTlt : T < m := lt_of_le_of_ne hTm hTm_eq
          let p : ℝ := ((T - k : ℕ) : ℝ) / ((m - k : ℕ) : ℝ)
          have hp : p ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨div_pos (Nat.cast_pos.mpr (by omega)) hmk_real,
              (div_lt_one hmk_real).mpr (by exact_mod_cast (show T - k < m - k by omega))⟩
          let Δ : ℝ := (ε' / 2) * (k : ℝ)
          have hΔ : 0 < Δ := by positivity
          have hμΔ : (T : ℝ) * (k : ℝ) / (m : ℝ) - ε' * (k : ℝ) ≤ (k : ℝ) * p - Δ := by
            have hdiff : (T : ℝ) * (k : ℝ) / (m : ℝ) - (k : ℝ) * p ≤ Δ := by
              dsimp [p, Δ]
              field_simp [hm_real.ne', hmk_real.ne']
              rw [Nat.cast_sub hTle.le, Nat.cast_sub hkm.le]
              have h1 : (T : ℝ) * (k : ℝ) * ((m : ℝ) - (k : ℝ)) -
                  (k : ℝ) * ((T : ℝ) - (k : ℝ)) * (m : ℝ) =
                  (k : ℝ) ^ 2 * ((m : ℝ) - (T : ℝ)) := by ring
              have hmT : (m : ℝ) - (T : ℝ) ≤ (m : ℝ) := sub_le_self _ (Nat.cast_nonneg T)
              have h2 : (k : ℝ) ^ 2 * ((m : ℝ) - (T : ℝ)) ≤ (k : ℝ) ^ 2 * (m : ℝ) :=
                mul_le_mul_of_nonneg_left hmT (sq_nonneg _)
              have hkc := mul_le_mul_of_nonneg_right hk_cross hk_real.le
              rw [Nat.cast_sub hkm.le] at hkc
              nlinarith
            dsimp [Δ] at hdiff ⊢; linarith
          have hsub : badLo ⊆ Finset.univ.filter
              (fun π ↦ (bernoulliSum X π : ℝ) ≤ (k : ℝ) * p - Δ) := fun π hπ ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hπ).2.le.trans hμΔ⟩
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun _ _ _ ↦ ENNReal.toReal_nonneg)).trans ?_
          refine (adaptive_bernoulli_lower_tail D hp (hcond_lo hkm hTle.le) hΔ).trans
            (Real.exp_le_exp.mpr ?_)
          rw [neg_le_neg_iff]
          have hp_nn : 0 ≤ p := hp.1.le
          have hden : 2 * ((k : ℝ) - ((k : ℝ) * p - Δ)) ≤ 2 * (k : ℝ) * (1 + ε' / 2) := by
            dsimp [Δ]; nlinarith
          have hden_pos : 0 < 2 * ((k : ℝ) - ((k : ℝ) * p - Δ)) := by
            have := hp.2; nlinarith [mul_lt_mul_of_pos_left this hk_real]
          calc rate * (k : ℝ)
              = Δ ^ 2 / (2 * (k : ℝ) * (1 + ε' / 2)) := by
                dsimp [rate, Δ]; field_simp [hk_real.ne', (show (0 : ℝ) < 1 +
                  ε' / 2 by linarith).ne']
                ring
            _ ≤ Δ ^ 2 / (2 * ((k : ℝ) - ((k : ℝ) * p - Δ))) :=
                div_le_div_of_nonneg_left (sq_nonneg Δ) hden_pos hden
    calc (∑ π ∈ Finset.univ.filter _, (D π).toReal)
        ≤ ∑ π ∈ badUp ∪ badLo, (D π).toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_bad fun _ _ _ ↦ ENNReal.toReal_nonneg
      _ ≤ (∑ π ∈ badUp, (D π).toReal) + (∑ π ∈ badLo, (D π).toReal) :=
          by rw [← Finset.sum_union_inter]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun _
            _ ↦ ENNReal.toReal_nonneg)
      _ ≤ 2 * Real.exp (-(rate * (k : ℝ))) := by linarith
  -- Union bound over all `(i, j) : Fin ℓ × Fin ℓ`.
  let goodSet := Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦
    ∀ i j : Fin ℓ,
      (Dicut.densityMatrix E t ht i j : ℝ) - ε' * (m : ℝ) ≤
        randOrderEstimate (permuteList E π) t ht k i j ∧
      randOrderEstimate (permuteList E π) t ht k i j ≤
        (Dicut.densityMatrix E t ht i j : ℝ) + ε' * (m : ℝ)
  let badSet := Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦ π ∉ goodSet
  have hcomp_sum : (∑ π ∈ goodSet, (D π).toReal) + (∑ π ∈ badSet, (D π).toReal) = 1 := by
    have h := Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ goodSet)
      (fun π ↦ (D π).toReal)
    rw [show Finset.univ.filter (· ∈ goodSet) = goodSet by ext; simp] at h
    rw [h]
    have h1 := congrArg ENNReal.toReal D.tsum_coe
    rwa [tsum_fintype, ENNReal.toReal_sum fun π _ ↦ D.apply_ne_top π, ENNReal.toReal_one] at h1
  have hbad_sub : badSet ⊆ (Finset.univ : Finset (Fin ℓ × Fin ℓ)).biUnion fun p ↦
      Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦
        ¬ ((Dicut.densityMatrix E t ht p.1 p.2 : ℝ) - ε' * (m : ℝ) ≤
            randOrderEstimate (permuteList E π) t ht k p.1 p.2 ∧
          randOrderEstimate (permuteList E π) t ht k p.1 p.2 ≤
            (Dicut.densityMatrix E t ht p.1 p.2 : ℝ) + ε' * (m : ℝ)) := by
    intro π hπ
    simp only [badSet, goodSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hπ
    obtain ⟨i, j, hij⟩ := hπ
    exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
  have hbad_le : (∑ π ∈ badSet, (D π).toReal) ≤ 1 / 3 := by
    have hrate_pos : 0 < rate := by dsimp [rate]; positivity
    have hlog_le : Real.log (6 * (ℓ : ℝ) ^ 2 + 1) ≤ rate * (k : ℝ) := by
      have hk_ge : (8 * (1 + ε' / 2) / ε' ^ 2) * Real.log (6 * (ℓ : ℝ) ^ 2 + 1) ≤ (k : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
      have hinv : rate⁻¹ = 8 * (1 + ε' / 2) / ε' ^ 2 := by dsimp [rate]; field_simp
      rw [← hinv] at hk_ge
      have hmul := mul_le_mul_of_nonneg_left hk_ge hrate_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hrate_pos.ne', one_mul] at hmul
    have hexp_le : Real.exp (-(rate * (k : ℝ))) ≤ (6 * (ℓ : ℝ) ^ 2 + 1)⁻¹ := by
      rw [Real.exp_neg]
      refine (inv_anti₀ (by positivity) (Real.exp_le_exp.mpr hlog_le)).trans_eq ?_
      rw [Real.exp_log (by positivity)]
    calc ∑ π ∈ badSet, (D π).toReal
        ≤ ∑ p : Fin ℓ × Fin ℓ, ∑ π ∈ Finset.univ.filter _, (D π).toReal :=
          (Finset.sum_le_sum_of_subset_of_nonneg hbad_sub
            fun _ _ _ ↦ ENNReal.toReal_nonneg).trans
            (by
              have hbu : ∀ (S : Finset (Fin ℓ × Fin ℓ)) (g : Fin ℓ × Fin ℓ → Finset (Equiv.Perm
                (Fin m))),
                  (∑ π ∈ S.biUnion g, (D π).toReal) ≤ ∑ p ∈ S, ∑ π ∈ g p, (D π).toReal := by
                intro S g; induction S using Finset.induction_on with
                | empty => simp
                | @insert a S ha ih =>
                  rw [Finset.biUnion_insert, Finset.sum_insert ha]
                  have hu := Finset.sum_union_inter (s₁ := g a) (s₂ := S.biUnion g) (f := fun π ↦
                    (D π).toReal)
                  linarith [ih, Finset.sum_nonneg (s := g a ∩ S.biUnion g) fun π _ ↦
                    (ENNReal.toReal_nonneg : 0 ≤ (D π).toReal)]
              exact hbu _ _)
      _ ≤ ∑ _p : Fin ℓ × Fin ℓ, 2 * Real.exp (-(rate * (k : ℝ))) :=
          Finset.sum_le_sum fun p _ ↦ hpair_bad p.1 p.2
      _ = 2 * ((ℓ : ℝ) ^ 2) * Real.exp (-(rate * (k : ℝ))) := by simp [sq]; ring
      _ ≤ 2 * ((ℓ : ℝ) ^ 2) * (6 * (ℓ : ℝ) ^ 2 + 1)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ ≤ 1 / 3 := by
          rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith [sq_nonneg (ℓ : ℝ)]
  linarith

/-- State type of the genuine single-pass random-order streaming algorithm (Algorithm 1 & 2,
`files/02-dicut-alg.tex:67–103`):
stores edge count `count ≤ M`, the first `m₀` edges `buf` (in arrival order, containing the first
`k ≤ m₀` edges), and for each of the `k` sampled edges the running `(outDeg, inDeg)` counters of
its two endpoints over all edges arriving *after* the first `k` edges. -/
structure RandOrderState (n k m₀ M : ℕ) where
  /-- Capped count of edges seen so far (`≤ M`). -/
  count : Fin (M + 1)
  /-- Buffer holding the first `min count m₀` edges (reversed for `O(1)` update). -/
  buf : { l : List (Fin n × Fin n) // l.length ≤ m₀ }
  /-- Post-prefix `(outDeg, inDeg)` counters for both endpoints of each of the first `k` edges. -/
  tailDegs : Fin k → (Fin (M + 1) × Fin (M + 1)) × (Fin (M + 1) × Fin (M + 1))

/-- Capped counter increment on `Fin (M + 1)` leaving `M` fixed. -/
def capInc (M : ℕ) (x : Fin (M + 1)) : Fin (M + 1) :=
  if h : x.val < M then ⟨x.val + 1, Nat.succ_lt_succ h⟩ else x

/-- Below the cap `M`, `capInc M x` increments `x.val` by `1`. -/
lemma capInc_val {M : ℕ} {x : Fin (M + 1)} (hx : x.val < M) :
    (capInc M x).val = x.val + 1 := by simp [capInc, hx]

/-- Genuine single-pass `Cslib.Streaming.Algorithm` implementing Algorithm 1
(`Random-Order-Dicut_ε`, `files/02-dicut-alg.tex:67–80`). -/
def randOrderDicutStreamAlg (ε : ℝ) (n M : ℕ) :
    let ε' : ℝ := ε / (8 * (Dicut.fjBuckets : ℝ) ^ 2)
    let km := randOrderParams Dicut.fjBuckets ε'
    Cslib.Streaming.Algorithm (RandOrderState n km.1 km.2 M) (Fin n × Fin n) ℝ :=
  let ε' : ℝ := ε / (8 * (Dicut.fjBuckets : ℝ) ^ 2)
  let km := randOrderParams Dicut.fjBuckets ε'
  let k := km.1
  let m₀ := km.2
  let ht := Dicut.fjThresholds_isBiasThresholds
  { init :=
      { count := 0
        buf := ⟨[], Nat.zero_le _⟩
        tailDegs := fun _ ↦ ((0, 0), (0, 0)) }
    update := fun st e ↦
      let buf' : { l : List (Fin n × Fin n) // l.length ≤ m₀ } :=
        if h : st.buf.1.length < m₀ then ⟨st.buf.1 ++ [e], by simp; omega⟩ else st.buf
      let td' : Fin k → (Fin (M + 1) × Fin (M + 1)) × (Fin (M + 1) × Fin (M + 1)) :=
        if k ≤ st.count.val then
          fun s ↦
            let prev := st.tailDegs s
            if hs : s.val < st.buf.1.length then
              let es := st.buf.1[s.val]
              let d1 := (if e.1 = es.1 then capInc M prev.1.1 else prev.1.1,
                         if e.2 = es.1 then capInc M prev.1.2 else prev.1.2)
              let d2 := (if e.1 = es.2 then capInc M prev.2.1 else prev.2.1,
                         if e.2 = es.2 then capInc M prev.2.2 else prev.2.2)
              (d1, d2)
            else prev
        else st.tailDegs
      { count := capInc M st.count
        buf := buf'
        tailDegs := td' }
    output := fun st ↦
      let m := st.count.val
      if m < m₀ then
        let N : Fin Dicut.fjBuckets → Fin Dicut.fjBuckets → ℝ := fun i j ↦
          (Dicut.densityMatrix st.buf.1 Dicut.fjThresholds ht i j : ℝ)
        dicutSnapshotOutput ε m N
      else
        let H := st.buf.1.take k
        let biasFrom (v : Fin n) (tail : Fin (M + 1) × Fin (M + 1)) : ℝ :=
          let od : ℝ := (Dicut.outDeg H v + tail.1.val : ℕ)
          let id : ℝ := (Dicut.inDeg H v + tail.2.val : ℕ)
          (od - id) / (od + id)
        let subCount (i j : Fin Dicut.fjBuckets) : ℕ :=
          (Finset.univ.filter fun s : Fin k ↦
            if hs : s.val < H.length then
              let es := H[s.val]
              let b1 := biasFrom es.1 (st.tailDegs s).1
              let b2 := biasFrom es.2 (st.tailDegs s).2
              decide (Dicut.biasBucket Dicut.fjThresholds ht b1 = i ∧
                Dicut.biasBucket Dicut.fjThresholds ht b2 = j) = true
            else false).card
        let N : Fin Dicut.fjBuckets → Fin Dicut.fjBuckets → ℝ := fun i j ↦
          ((m : ℝ) / (k : ℝ)) * (subCount i j : ℝ)
        dicutSnapshotOutput ε m N }

private lemma randOrderDicutStreamAlg_run (ε : ℝ) (n M : ℕ) (σ : List (Fin n × Fin n))
    (hσ : σ.length ≤ M) (hε : 0 < ε) :
    let ε' : ℝ := ε / (8 * (Dicut.fjBuckets : ℝ) ^ 2)
    let km := randOrderParams Dicut.fjBuckets ε'
    let ht := Dicut.fjThresholds_isBiasThresholds
    (randOrderDicutStreamAlg ε n M).run σ =
      if σ.length < km.2 then
        dicutSnapshotOutput ε σ.length
          (fun i j ↦ (Dicut.densityMatrix σ Dicut.fjThresholds ht i j : ℝ))
      else
        dicutSnapshotOutput ε σ.length
          (fun i j ↦ randOrderEstimate σ Dicut.fjThresholds ht km.1 i j) := by
  intro ε' km ht
  have hε' : 0 < ε' := div_pos hε (by norm_num [Dicut.fjBuckets_eq])
  have hkm_le : km.1 ≤ km.2 := (randOrderEstimate_correctness.{0} Dicut.fjThresholds ht hε').2.1
  let A := randOrderDicutStreamAlg ε n M
  -- State invariant proved by reverse induction on `σ`.
  have hinv : ∀ l : List (Fin n × Fin n), l.length ≤ M →
      (A.state l).count.val = l.length ∧
      (A.state l).buf.1 = l.take km.2 ∧
      (∀ hkl : km.1 ≤ l.length, ∀ s : Fin km.1,
        ((A.state l).tailDegs s).1.1.val =
          Dicut.outDeg (l.drop km.1) (l[s.val]'(lt_of_lt_of_le s.isLt hkl)).1 ∧
        ((A.state l).tailDegs s).1.2.val =
          Dicut.inDeg (l.drop km.1) (l[s.val]'(lt_of_lt_of_le s.isLt hkl)).1 ∧
        ((A.state l).tailDegs s).2.1.val =
          Dicut.outDeg (l.drop km.1) (l[s.val]'(lt_of_lt_of_le s.isLt hkl)).2 ∧
        ((A.state l).tailDegs s).2.2.val =
          Dicut.inDeg (l.drop km.1) (l[s.val]'(lt_of_lt_of_le s.isLt hkl)).2) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _
      refine ⟨by simp [A, randOrderDicutStreamAlg, Cslib.Streaming.Algorithm.state], by simp [A,
        randOrderDicutStreamAlg, Cslib.Streaming.Algorithm.state], fun hkl s ↦ absurd s.isLt (by
          simp at hkl; omega)⟩
    | append_singleton l e ih =>
      intro hlM
      have hl_lt : l.length < M := by simp at hlM; omega
      obtain ⟨hcnt, hbuf, htd⟩ := ih hl_lt.le
      have hstep : A.state (l ++ [e]) = A.update (A.state l) e := by
        simp [Cslib.Streaming.Algorithm.state_append, Cslib.Streaming.Algorithm.stateFrom_cons,
          Cslib.Streaming.Algorithm.stateFrom_nil]
      rw [hstep]
      refine ⟨?_, ?_, ?_⟩
      · change (capInc M (A.state l).count).val = (l ++ [e]).length
        rw [capInc_val (hcnt ▸ hl_lt), hcnt]; simp
      · have hupd : (A.update (A.state l) e).buf.1 =
            if (A.state l).buf.1.length < km.2 then (A.state l).buf.1 ++ [e]
            else (A.state l).buf.1 := by
          dsimp only [A, randOrderDicutStreamAlg, km, ε']; split_ifs <;> rfl
        rw [hupd, hbuf]
        by_cases hlt : (l.take km.2).length < km.2
        · have hl_lt_m0 : l.length < km.2 := by simp at hlt; omega
          rw [ite_eq_left hlt, List.take_of_length_le hl_lt_m0.le,
            List.take_of_length_le (show (l ++ [e]).length ≤ km.2 by simp; omega)]
        · have hl_ge_m0 : km.2 ≤ l.length := by simp at hlt; omega
          rw [ite_eq_right hlt, List.take_append_of_le_length hl_ge_m0]
      · intro hkle s
        have hget : (l ++ [e])[s.val]'(lt_of_lt_of_le s.isLt hkle) =
            if hs : s.val < l.length then l[s.val] else e := by
          split_ifs with hs
          · exact List.getElem_append_left hs
          · have hse : s.val = l.length := by have := s.isLt; simp at hkle; omega
            simp [hse]
        have htd_upd : (A.update (A.state l) e).tailDegs =
            if km.1 ≤ (A.state l).count.val then fun s' ↦
              let prev := (A.state l).tailDegs s'
              if hs : s'.val < (A.state l).buf.1.length then
                let es := (A.state l).buf.1[s'.val]
                ((if e.1 = es.1 then capInc M prev.1.1 else prev.1.1,
                  if e.2 = es.1 then capInc M prev.1.2 else prev.1.2),
                 (if e.1 = es.2 then capInc M prev.2.1 else prev.2.1,
                  if e.2 = es.2 then capInc M prev.2.2 else prev.2.2))
              else prev
            else (A.state l).tailDegs := rfl
        rw [htd_upd]
        by_cases hkl : km.1 ≤ l.length
        · have hs_l : s.val < l.length := lt_of_lt_of_le s.isLt hkl
          have hs_buf : s.val < (A.state l).buf.1.length := by
            rw [hbuf, List.length_take]; exact lt_min (lt_of_lt_of_le s.isLt hkm_le) hs_l
          have hbuf_s : (A.state l).buf.1[s.val] = l[s.val]'(lt_of_lt_of_le s.isLt hkl) := by
            simp [hbuf]
          have hdrop : (l ++ [e]).drop km.1 = l.drop km.1 ++ [e] :=
            List.drop_append_of_le_length hkl
          have hcnt_k : km.1 ≤ (A.state l).count.val := hcnt ▸ hkl
          obtain ⟨ho1, hi1, ho2, hi2⟩ := htd hkl s
          have hdeg_lt : ∀ d : ℕ, d ≤ (l.drop km.1).length → d < M := fun d hd ↦ by
            simp at hd; omega
          have hout_app : ∀ v : Fin n,
              Dicut.outDeg (l.drop km.1 ++ [e]) v =
                Dicut.outDeg (l.drop km.1) v + if e.1 = v then 1 else 0 := fun v ↦ by
            by_cases hv : e.1 = v <;> simp [Dicut.outDeg_eq_length_filter, List.filter_append, hv]
          have hin_app : ∀ v : Fin n,
              Dicut.inDeg (l.drop km.1 ++ [e]) v =
                Dicut.inDeg (l.drop km.1) v + if e.2 = v then 1 else 0 := fun v ↦ by
            by_cases hv : e.2 = v <;> simp [Dicut.inDeg_eq_length_filter, List.filter_append, hv]
          simp only [hcnt_k, ↓reduceIte, hs_buf, ↓reduceDIte, hbuf_s, hdrop,
            List.getElem_append_left hs_l, hout_app, hin_app]
          have hout_le : ∀ v, Dicut.outDeg (l.drop km.1) v ≤ (l.drop km.1).length := fun v ↦ by
            rw [Dicut.outDeg_eq_length_filter]; exact List.length_filter_le _ _
          have hin_le : ∀ v, Dicut.inDeg (l.drop km.1) v ≤ (l.drop km.1).length := fun v ↦ by
            rw [Dicut.inDeg_eq_length_filter]; exact List.length_filter_le _ _
          have ho1_lt : ((A.state l).tailDegs s).1.1.val < M := hdeg_lt _ (ho1 ▸ hout_le _)
          have hi1_lt : ((A.state l).tailDegs s).1.2.val < M := hdeg_lt _ (hi1 ▸ hin_le _)
          have ho2_lt : ((A.state l).tailDegs s).2.1.val < M := hdeg_lt _ (ho2 ▸ hout_le _)
          have hi2_lt : ((A.state l).tailDegs s).2.2.val < M := hdeg_lt _ (hi2 ▸ hin_le _)
          refine ⟨?_, ?_, ?_, ?_⟩
          · split_ifs
            · exact (capInc_val ho1_lt).trans (congrArg (· + 1) ho1)
            · exact ho1
          · split_ifs
            · exact (capInc_val hi1_lt).trans (congrArg (· + 1) hi1)
            · exact hi1
          · split_ifs
            · exact (capInc_val ho2_lt).trans (congrArg (· + 1) ho2)
            · exact ho2
          · split_ifs
            · exact (capInc_val hi2_lt).trans (congrArg (· + 1) hi2)
            · exact hi2
        · have heq_k : (l ++ [e]).length = km.1 := by simp at hkle ⊢; omega
          have hcnt_nk : ¬ km.1 ≤ (A.state l).count.val := hcnt ▸ hkl
          have hdrop_nil : (l ++ [e]).drop km.1 = [] := List.drop_eq_nil_of_le heq_k.le
          have hcount_all : ∀ q : List (Fin n × Fin n), q.length ≤ M →
              (A.state q).count.val = q.length := by
            intro q
            induction q using List.reverseRecOn with
            | nil => exact fun _ ↦ rfl
            | append_singleton q b ihr2 =>
              intro hbM
              have hb_lt : q.length < M := by simp at hbM; omega
              simp only [Cslib.Streaming.Algorithm.state_append,
                Cslib.Streaming.Algorithm.stateFrom_cons,
                Cslib.Streaming.Algorithm.stateFrom_nil]
              change (capInc M (A.state q).count).val = (q ++ [b]).length
              rw [capInc_val (ihr2 hb_lt.le ▸ hb_lt), ihr2 hb_lt.le]; simp
          have hinit_td : ∀ r : List (Fin n × Fin n), r.length < km.1 →
              (A.state r).tailDegs s = ((0, 0), (0, 0)) := by
            intro r
            induction r using List.reverseRecOn with
            | nil => intro _; rfl
            | append_singleton r a ihr =>
              intro hrk
              have hrk' : r.length < km.1 := by simp at hrk; omega
              have hrc := hcount_all r (by omega)
              simp only [Cslib.Streaming.Algorithm.state_append,
                Cslib.Streaming.Algorithm.stateFrom_cons,
                Cslib.Streaming.Algorithm.stateFrom_nil]
              have hnot : ¬ km.1 ≤ (A.state r).count.val := by omega
              change (if km.1 ≤ (A.state r).count.val then _ else (A.state r).tailDegs) s = _
              rw [ite_eq_right hnot, ihr hrk']
          simp [hcnt_nk, hdrop_nil, hinit_td l (not_le.mp hkl), Dicut.outDeg_eq_length_filter,
            Dicut.inDeg_eq_length_filter]
  obtain ⟨hcnt, hbuf, htd⟩ := hinv σ hσ
  have hrun : A.run σ =
      if (A.state σ).count.val < km.2 then
        dicutSnapshotOutput ε (A.state σ).count.val
          (fun i j ↦ (Dicut.densityMatrix (A.state σ).buf.1 Dicut.fjThresholds ht i j : ℝ))
      else
        let H := (A.state σ).buf.1.take km.1
        let biasFrom (v : Fin n) (tail : Fin (M + 1) × Fin (M + 1)) : ℝ :=
          (((Dicut.outDeg H v + tail.1.val : ℕ) : ℝ) -
            ((Dicut.inDeg H v + tail.2.val : ℕ) : ℝ)) /
          (((Dicut.outDeg H v + tail.1.val : ℕ) : ℝ) +
            ((Dicut.inDeg H v + tail.2.val : ℕ) : ℝ))
        let subCount (i j : Fin Dicut.fjBuckets) : ℕ :=
          (Finset.univ.filter fun s : Fin km.1 ↦
            if hs : s.val < H.length then
              decide (Dicut.biasBucket Dicut.fjThresholds ht
                  (biasFrom H[s.val].1 ((A.state σ).tailDegs s).1) = i ∧
                Dicut.biasBucket Dicut.fjThresholds ht
                  (biasFrom H[s.val].2 ((A.state σ).tailDegs s).2) = j) = true
            else false).card
        dicutSnapshotOutput ε (A.state σ).count.val
          (fun i j ↦ (((A.state σ).count.val : ℝ) / (km.1 : ℝ)) * (subCount i j : ℝ)) := rfl
  change A.run σ = _
  rw [hrun, hcnt, hbuf]
  split_ifs with hlt
  · rw [List.take_of_length_le hlt.le]
  · have hge_m0 : km.2 ≤ σ.length := not_lt.mp hlt
    have hge_k : km.1 ≤ σ.length := hkm_le.trans hge_m0
    have htake_k : (σ.take km.2).take km.1 = σ.take km.1 := by
      rw [List.take_take, Nat.min_eq_left hkm_le]
    simp only [htake_k]
    congr 1; funext i j
    simp only [randOrderEstimate]
    congr 2
    have hout_split : ∀ v : Fin n,
        Dicut.outDeg (σ.take km.1) v + Dicut.outDeg (σ.drop km.1) v = Dicut.outDeg σ v := fun v ↦ by
      simp only [Dicut.outDeg_eq_length_filter, ← List.length_append, ← List.filter_append,
        List.take_append_drop]
    have hin_split : ∀ v : Fin n,
        Dicut.inDeg (σ.take km.1) v + Dicut.inDeg (σ.drop km.1) v = Dicut.inDeg σ v := fun v ↦ by
      simp only [Dicut.inDeg_eq_length_filter, ← List.length_append, ← List.filter_append,
        List.take_append_drop]
    have hlen_H : (σ.take km.1).length = km.1 := List.length_take_of_le hge_k
    have hcard_filter : ∀ (L : List (Fin n × Fin n)) (p : Fin n × Fin n → Bool),
        (Finset.univ.filter fun s : Fin L.length ↦ p L[s.val] = true).card =
          (L.filter p).length := by
      intro L p
      induction L with
      | nil => simp
      | cons a tl ih =>
        rw [List.filter_cons]
        have hc : (Finset.univ.filter fun s : Fin (tl.length + 1) ↦ p (a :: tl)[s.val] =
          true).card =
            (if p a = true then 1 else 0) +
            (Finset.univ.filter fun s : Fin tl.length ↦ p tl[s.val] = true).card := by
          rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]; rfl
        change (Finset.univ.filter fun s : Fin (tl.length + 1) ↦ p (a :: tl)[s.val] = true).card = _
        rw [hc, ih]; by_cases ha : p a = true <;> simp [ha, add_comm]
    rw [subDensityMatrix, ← hcard_filter (σ.take km.1)]
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun ⟨s, hs_mem⟩ ↦ ⟨⟨s.val, by rw [hlen_H]; exact s.isLt⟩, by
          have hs : s.val < (σ.take km.1).length := by rw [hlen_H]; exact s.isLt
          obtain ⟨ho1, hi1, ho2, hi2⟩ := htd hge_k s
          have hget : (σ.take km.1)[s.val] = σ[s.val]'(lt_of_lt_of_le s.isLt hge_k) := by simp
          simpa only [hs, ↓reduceDIte, hget, ho1, hi1, ho2, hi2, hout_split, hin_split,
            Dicut.bias_eq_div] using hs_mem⟩
        invFun := fun ⟨s, hs_mem⟩ ↦
          let s' : Fin km.1 := ⟨s.val, lt_of_lt_of_eq s.isLt hlen_H⟩
          ⟨s', by
            obtain ⟨ho1, hi1, ho2, hi2⟩ := htd hge_k s'
            have hget : (σ.take km.1)[s.val] = σ[s.val]'(lt_of_lt_of_le s'.isLt hge_k) := by simp
            simpa only [s.isLt, ↓reduceDIte, hget, ho1, hi1, ho2, hi2, hout_split, hin_split,
              Dicut.bias_eq_div, s'] using hs_mem⟩
        left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
        right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }

/-- Explicit `O(log n)` space upper bound for `RandOrderState n k m₀ M`:
`Fintype.card (RandOrderState n k m₀ M) ≤ 2 ^ b` for
`b = (4 * k + 1) * clog 2 (M + 1) + m₀ * clog 2 (n ^ 2 + 1)`. -/
private noncomputable instance instFintypeBoundedList (α : Type*) [Fintype α] (m₀ : ℕ) :
    Fintype { l : List α // l.length ≤ m₀ } :=
  Fintype.ofInjective
    (fun (l : { l : List α // l.length ≤ m₀ }) (i : Fin m₀) ↦ l.1[i.val]?)
    (fun l₁ l₂ hEq ↦ Subtype.ext <| List.ext_getElem? fun i ↦ by
      by_cases hi : i < m₀
      · exact congrFun hEq ⟨i, hi⟩
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)])

private noncomputable instance instFintypeRandOrderState (n k m₀ M : ℕ) :
    Fintype (RandOrderState n k m₀ M) :=
  Fintype.ofEquiv
    (Fin (M + 1) × { l : List (Fin n × Fin n) // l.length ≤ m₀ } ×
      (Fin k → (Fin (M + 1) × Fin (M + 1)) × (Fin (M + 1) × Fin (M + 1))))
    { toFun := fun ⟨c, b, td⟩ ↦ ⟨c, b, td⟩
      invFun := fun s ↦ (s.count, s.buf, s.tailDegs)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

private lemma card_randOrderState_le (n k m₀ M : ℕ) :
    Fintype.card (RandOrderState n k m₀ M) ≤
      (M + 1) ^ (4 * k + 1) * (n ^ 2 + 1) ^ m₀ := by
  classical
  let eState : RandOrderState n k m₀ M ≃
      Fin (M + 1) × { l : List (Fin n × Fin n) // l.length ≤ m₀ } ×
        (Fin k → (Fin (M + 1) × Fin (M + 1)) × (Fin (M + 1) × Fin (M + 1))) :=
    { toFun := fun s ↦ (s.count, s.buf, s.tailDegs)
      invFun := fun ⟨c, b, td⟩ ↦ ⟨c, b, td⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hbuf_card : Fintype.card { l : List (Fin n × Fin n) // l.length ≤ m₀ } ≤
      (n ^ 2 + 1) ^ m₀ := by
    let f : { l : List (Fin n × Fin n) // l.length ≤ m₀ } →
        (Fin m₀ → Option (Fin n × Fin n)) := fun l i ↦ l.1[i.val]?
    have hinj : Function.Injective f := fun l₁ l₂ hEq ↦ Subtype.ext <| by
      refine List.ext_getElem? fun i ↦ ?_
      by_cases hi : i < m₀
      · exact congrFun hEq ⟨i, hi⟩
      · have h1 : l₁.1[i]? = none := List.getElem?_eq_none (by omega)
        have h2 : l₂.1[i]? = none := List.getElem?_eq_none (by omega)
        rw [h1, h2]
    calc Fintype.card { l : List (Fin n × Fin n) // l.length ≤ m₀ }
        ≤ Fintype.card (Fin m₀ → Option (Fin n × Fin n)) := Fintype.card_le_of_injective f hinj
      _ = (n ^ 2 + 1) ^ m₀ := by simp [sq]
  rw [Fintype.card_congr eState, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have htd : ((M + 1) * (M + 1) * ((M + 1) * (M + 1))) ^ k = (M + 1) ^ (4 * k) := by
    rw [show (M + 1) * (M + 1) * ((M + 1) * (M + 1)) = (M + 1) ^ 4 by ring, ← pow_mul]
  rw [htd]
  calc (M + 1) * (Fintype.card { l : List (Fin n × Fin n) // l.length ≤ m₀ } * (M + 1) ^ (4 * k))
      = (M + 1) ^ (4 * k + 1) * Fintype.card { l : List (Fin n × Fin n) // l.length ≤ m₀ } := by
        rw [pow_succ]; ring
    _ ≤ (M + 1) ^ (4 * k + 1) * (n ^ 2 + 1) ^ m₀ := Nat.mul_le_mul_left _ hbuf_card

private lemma space_bits_log_bound {n k m₀ : ℕ} {c : ℝ} (hn : 2 ≤ n) :
    let M : ℕ := ⌊(n : ℝ) ^ c⌋₊
    Fintype.card (RandOrderState n k m₀ M) ≤
      2 ^ (((4 * k + 1) * (⌈c⌉₊ + 1) + 3 * m₀) * Nat.clog 2 n) := by
  intro M
  have hlog_pos : 1 ≤ Nat.clog 2 n :=
    Nat.clog_pos Nat.one_lt_two (by omega)
  have hn_pow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog Nat.one_lt_two n
  have hM1 : M + 1 ≤ 2 ^ ((⌈c⌉₊ + 1) * Nat.clog 2 n) := by
    have hM_le : M ≤ n ^ ⌈c⌉₊ := by
      have hreal : (M : ℝ) ≤ (n : ℝ) ^ ⌈c⌉₊ :=
        (Nat.floor_le (by positivity)).trans
          (by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
              (Nat.le_ceil c))
      exact_mod_cast hreal
    calc M + 1 ≤ n ^ ⌈c⌉₊ + n ^ ⌈c⌉₊ :=
          Nat.add_le_add hM_le (Nat.one_le_pow _ _ (by omega))
      _ = 2 * n ^ ⌈c⌉₊ := (two_mul _).symm
      _ ≤ 2 ^ Nat.clog 2 n * (2 ^ Nat.clog 2 n) ^ ⌈c⌉₊ :=
          Nat.mul_le_mul (by calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ Nat.clog 2 n := Nat.pow_le_pow_right (by norm_num) hlog_pos)
              (Nat.pow_le_pow_left hn_pow _)
      _ = 2 ^ ((⌈c⌉₊ + 1) * Nat.clog 2 n) := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
  have hn21 : n ^ 2 + 1 ≤ 2 ^ (3 * Nat.clog 2 n) := by
    have h2 : 2 ≤ 2 ^ Nat.clog 2 n := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ Nat.clog 2 n := Nat.pow_le_pow_right (by norm_num) hlog_pos
    calc n ^ 2 + 1 ≤ n ^ 2 + n ^ 2 := Nat.add_le_add_left (by nlinarith) _
      _ = 2 * n ^ 2 := (two_mul _).symm
      _ ≤ 2 ^ Nat.clog 2 n * (2 ^ Nat.clog 2 n) ^ 2 :=
          Nat.mul_le_mul h2 (Nat.pow_le_pow_left hn_pow 2)
      _ = 2 ^ (3 * Nat.clog 2 n) := by rw [← pow_mul, ← pow_add]; congr 1; ring
  calc Fintype.card (RandOrderState n k m₀ M)
      ≤ (M + 1) ^ (4 * k + 1) * (n ^ 2 + 1) ^ m₀ := card_randOrderState_le n k m₀ M
    _ ≤ (2 ^ ((⌈c⌉₊ + 1) * Nat.clog 2 n)) ^ (4 * k + 1) *
          (2 ^ (3 * Nat.clog 2 n)) ^ m₀ :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hM1 _) (Nat.pow_le_pow_left hn21 _)
    _ = 2 ^ (((4 * k + 1) * (⌈c⌉₊ + 1) + 3 * m₀) * Nat.clog 2 n) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring

/-- **Theorem 2.1 (Random-ordering algorithm)** (`\label{thm:rand-ord-alg}`,
`files/02-dicut-alg.tex:5–8`): for every `ε > 0` and `c > 0`, there exists a constant `C > 0` such
that for every `n ≥ 2`, there is a single-pass streaming algorithm `ALG` using at most `C * log n`
bits of space that on any loopless directed graph `E` on `Fin n` with `|E| ≤ n^c`, fed in uniformly
random edge order, outputs an `(α_FJ - ε)`-approximation to `val_𝒢` with probability at least
`2 / 3`. -/
theorem random_order_dicut_theorem {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ ALG : DetStreamAlg (Fin n × Fin n) ℝ,
        (ALG.space : ℝ) ≤ C * Real.log (n : ℝ) ∧
        ∀ E : List (Fin n × Fin n), IsLoopless E → (E.length : ℝ) ≤ (n : ℝ) ^ c →
          (2 / 3 : ℝ) ≤
            (((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin E.length))).toOuterMeasure
              {π | IsDicutApprox (Dicut.fjAlpha - ε) E (ALG.eval (permuteList E π))}).toReal) := by
  classical
  simp_rw [pmf_toOuterMeasure_eq_sum_filter]
  by_cases hε_big : Dicut.fjAlpha ≤ ε
  · -- When `ε ≥ α_FJ`, outputting `0` in `0` space gives `(α_FJ - ε) val ≤ 0 ≤ val` with prob `1`.
    refine ⟨1, zero_lt_one, fun n hn ↦ ⟨⟨0, fun _ s ↦ s, fun _ ↦ 0⟩, ?_, fun E _ _ ↦ ?_⟩⟩
    · simp only [Nat.cast_zero, one_mul]
      exact (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).le
    · have hall : Finset.univ.filter (fun π : Equiv.Perm (Fin E.length) ↦
          IsDicutApprox (Dicut.fjAlpha - ε) E 0) = Finset.univ := by
        refine Finset.eq_univ_iff_forall.mpr fun π ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _), Nat.cast_nonneg _⟩
      simp_rw [DetStreamAlg.eval_eq_out]
      rw [hall]
      have h1 := congrArg ENNReal.toReal
        (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin E.length))).tsum_coe
      rw [tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _, ENNReal.toReal_one] at h1
      linarith
  push Not at hε_big
  let ε' : ℝ := ε / (8 * (Dicut.fjBuckets : ℝ) ^ 2)
  have hε' : 0 < ε' := div_pos hε (by norm_num [Dicut.fjBuckets_eq])
  let km := randOrderParams Dicut.fjBuckets ε'
  let ht := Dicut.fjThresholds_isBiasThresholds
  let K : ℕ := (4 * km.1 + 1) * (⌈c⌉₊ + 1) + 3 * km.2
  refine ⟨(2 * K + 1 : ℝ) / Real.log 2, div_pos (by positivity) (Real.log_pos one_lt_two),
    fun n hn ↦ ?_⟩
  let M : ℕ := ⌊(n : ℝ) ^ c⌋₊
  let b : ℕ := K * Nat.clog 2 n
  have hspace : (randOrderDicutStreamAlg ε n M).SpaceLE M b :=
    Cslib.Streaming.Algorithm.spaceLE_of_card_le (space_bits_log_bound hn)
  obtain ⟨ALG, hALG_sp, hALG_eq⟩ :=
    DetStreamAlg.exists_of_cslib_spaceLE (randOrderDicutStreamAlg ε n M) hspace
  have hclog_le : (Nat.clog 2 n : ℝ) ≤ 2 * (Real.log (n : ℝ) / Real.log 2) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlogn : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log zero_lt_two (by exact_mod_cast hn)
    have hlt : (2 : ℝ) ^ (Nat.clog 2 n - 1) < (n : ℝ) := by
      have hc_pos : 1 ≤ Nat.clog 2 n := Nat.clog_pos Nat.one_lt_two (by omega)
      have hnat : 2 ^ (Nat.clog 2 n - 1) < n :=
        (Nat.clog_le_iff_le_pow Nat.one_lt_two).not.mp (by omega) |> Nat.lt_of_not_ge
      exact_mod_cast hnat
    have hlog_lt := Real.log_lt_log (by positivity) hlt
    rw [Real.log_pow] at hlog_lt
    have hc_pos : 1 ≤ Nat.clog 2 n := Nat.clog_pos Nat.one_lt_two (by omega)
    rw [Nat.cast_sub hc_pos, Nat.cast_one] at hlog_lt
    rw [mul_div_assoc', le_div_iff₀ hlog2]
    linarith
  have hsp_bound : (ALG.space : ℝ) ≤ ((2 * K + 1 : ℝ) / Real.log 2) * Real.log (n : ℝ) := by
    rw [hALG_sp]; push_cast [b]
    have h1 := mul_le_mul_of_nonneg_left hclog_le (Nat.cast_nonneg K)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
        (Real.log_pos one_lt_two).le
    calc (K : ℝ) * (Nat.clog 2 n : ℝ)
        ≤ (2 * (K : ℝ)) * (Real.log (n : ℝ) / Real.log 2) := by linarith
      _ ≤ (2 * (K : ℝ) + 1) * (Real.log (n : ℝ) / Real.log 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hlog_nn
      _ = ((2 * (K : ℝ) + 1) / Real.log 2) * Real.log (n : ℝ) := by ring
  refine ⟨ALG, hsp_bound, fun E hE hEM ↦ ?_⟩
  have hlenM : E.length ≤ M := Nat.le_floor hEM
  by_cases hsmall : E.length < km.2
  · have hall : ∀ π : Equiv.Perm (Fin E.length),
        IsDicutApprox (Dicut.fjAlpha - ε) E (ALG.eval (permuteList E π)) := fun π ↦ by
      have hperm := permuteList_perm E π
      rw [hALG_eq _ (by simpa using hlenM),
        randOrderDicutStreamAlg_run ε n M _ (by simpa using hlenM) hε]
      dsimp only [km, ε'] at hsmall
      simp only [length_permuteList, hsmall, ↓reduceIte, densityMatrix_of_perm hperm]
      exact dicutSnapshotOutput_approx E hE ⟨hε, hε_big⟩ _ fun i j ↦
        ⟨by linarith [mul_nonneg hε'.le (Nat.cast_nonneg E.length)],
         by linarith [mul_nonneg hε'.le (Nat.cast_nonneg E.length)]⟩
    rw [show Finset.univ.filter _ = Finset.univ by ext π; simp [hall π]]
    have h1 := congrArg ENNReal.toReal
      (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin E.length))).tsum_coe
    rw [tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _, ENNReal.toReal_one] at h1
    linarith
  · have hge : km.2 ≤ E.length := not_lt.mp hsmall
    have hcorr := (randOrderEstimate_correctness Dicut.fjThresholds ht hε').2.2 E hge
    refine hcorr.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun π hπ ↦ ?_)
      fun _ _ _ ↦ ENNReal.toReal_nonneg)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hALG_eq _ (by simpa using hlenM),
      randOrderDicutStreamAlg_run ε n M _ (by simpa using hlenM) hε]
    dsimp only [km, ε'] at hsmall
    simp only [length_permuteList, hsmall, ↓reduceIte]
    exact dicutSnapshotOutput_approx E hE ⟨hε, hε_big⟩ _ (Finset.mem_filter.mp hπ).2

/-- **Theorem 1.1 (Introduction — random-order `0.483`-approximation)**
(`\label{thm:intro-positive}`, `main.tex:108–110`): for every `c > 0`, there exists an `O(log n)`-
space single-pass streaming algorithm outputting a `0.483`-approximation to `Max-DICUT` on
`n`-vertex loopless directed graphs (`|E| ≤ n^c`) in random edge order with probability at least
`2 / 3`. -/
theorem intro_random_order_dicut {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ ALG : DetStreamAlg (Fin n × Fin n) ℝ,
        (ALG.space : ℝ) ≤ C * Real.log (n : ℝ) ∧
        ∀ E : List (Fin n × Fin n), IsLoopless E → (E.length : ℝ) ≤ (n : ℝ) ^ c →
          (2 / 3 : ℝ) ≤
            (((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin E.length))).toOuterMeasure
              {π | IsDicutApprox (483 / 1000 : ℝ) E (ALG.eval (permuteList E π))}).toReal) := by
  have hε : 0 < Dicut.fjAlpha - (483 / 1000 : ℝ) := sub_pos.mpr Dicut.fjAlpha_mem_Ioo.1
  have hα : Dicut.fjAlpha - (Dicut.fjAlpha - (483 / 1000 : ℝ)) = 483 / 1000 := by ring
  simpa only [hα] using random_order_dicut_theorem (ε := Dicut.fjAlpha - 483 / 1000) hε hc

end RandomOrderAlgorithm

end Papers.arxiv_2207_07158
