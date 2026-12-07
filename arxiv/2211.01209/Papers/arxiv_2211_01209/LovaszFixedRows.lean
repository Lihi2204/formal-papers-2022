module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mason R. Calbert, Ryan E. Dougherty, "Upper
   Bounds for Covering Arrays of Higher Index", arXiv:2211.01209 (v2),
   https://arxiv.org/abs/2211.01209v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.LovaszLocalLemma
public import Papers.arxiv_2211_01209.Basic
public import Papers.arxiv_2211_01209.LambertWBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset

/-!
# Lovász Local Lemma Covering Array Bounds and Fixed-Row Redundancy Bounds

This module formalizes under standard Lean axioms the Lovász local lemma upper bounds on
higher-index covering array numbers $\mathsf{CAN}_\lambda(t, k, v)$ and the fixed-row coverage
index lower bounds from Mason R. Calbert and Ryan E. Dougherty, *Upper Bounds for Covering Arrays
of Higher Index* (`arXiv:2211.01209v2`).

1. **Symmetric Lovász local lemma on finite event families**:
   `measureReal_iInter_compl_pos_of_symmetric_lll` and `exists_notMem_of_symmetric_lll` under
   $e p (d + 1) \le 1$.
2. **Column-subset uncovered events, overlap degree, and Local Lemma criterion**:
   `subsetUncoveredEvent`, `uniformArrayMeasure_real_subsetUncoveredEvent_le`,
   `choose_sub_lt_choose`, `card_overlapping_tSubsets_eq`, `tSubsetOverlapDigraph`,
   `isEventDependencyDigraph_subsetUncoveredEvent`,
   `exists_isCoveringArray_of_lll_binomialSum_le_one`, and
   `coveringArrayNumber_le_of_lll_binomialSum_le_one`.
3. **Closed-form $W_{-1}$ and logarithmic Local Lemma bounds and SLJ comparison**:
   `lllLambertArg`, `lllLambertArg_mem_Ioo`, `coveringArrayNumber_le_lll_lambertWNeg` (without the
   $+ 1$ term of the first-moment bound), `coveringArrayNumber_le_lll_log`,
   `lll_bound_lt_slj_bound_of_exp_mul_sub_le`, and
   `exists_cols_threshold_exp_mul_choose_sub_lt_choose`.
4. **Coverage redundancy $\lambda$ for a fixed number of rows $N$**:
   `fixedRowParam`, `fixedRows_lambertArg_mem_Ioo`, `one_le_fixedRows_lambda_of_lt`,
   `exists_isCoveringArray_fixedRows_lambertWNeg`, `exists_isCoveringArray_fixedRows_exp_log`,
   `fixedRowLLLParam`, `fixedRows_lll_lambertArg_mem_Ioo`, `one_le_fixedRows_lll_lambda`,
   `exists_isCoveringArray_fixedRows_lll_lambertWNeg`, and
   `exists_isCoveringArray_fixedRows_lll_exp_log`, together with concrete non-vacuity witnesses.

## Main declarations

- `Papers.arxiv_2211_01209.measureReal_iInter_compl_pos_of_symmetric_lll`,
  `Papers.arxiv_2211_01209.exists_notMem_of_symmetric_lll`.
- `Papers.arxiv_2211_01209.subsetUncoveredEvent`,
  `Papers.arxiv_2211_01209.uniformArrayMeasure_real_subsetUncoveredEvent_le`,
  `Papers.arxiv_2211_01209.choose_sub_lt_choose`,
  `Papers.arxiv_2211_01209.card_overlapping_tSubsets_eq`,
  `Papers.arxiv_2211_01209.tSubsetOverlapDigraph`,
  `Papers.arxiv_2211_01209.isEventDependencyDigraph_subsetUncoveredEvent`,
  `Papers.arxiv_2211_01209.exists_isCoveringArray_of_lll_binomialSum_le_one`,
  `Papers.arxiv_2211_01209.coveringArrayNumber_le_of_lll_binomialSum_le_one`.
- `Papers.arxiv_2211_01209.lllLambertArg`, `Papers.arxiv_2211_01209.lllLambertArg_mem_Ioo`,
  `Papers.arxiv_2211_01209.coveringArrayNumber_le_lll_lambertWNeg`,
  `Papers.arxiv_2211_01209.coveringArrayNumber_le_lll_log`,
  `Papers.arxiv_2211_01209.lll_bound_lt_slj_bound_of_exp_mul_sub_le`,
  `Papers.arxiv_2211_01209.exists_cols_threshold_exp_mul_choose_sub_lt_choose`.
- `Papers.arxiv_2211_01209.fixedRowParam`,
  `Papers.arxiv_2211_01209.fixedRows_lambertArg_mem_Ioo`,
  `Papers.arxiv_2211_01209.one_le_fixedRows_lambda_of_lt`,
  `Papers.arxiv_2211_01209.exists_isCoveringArray_fixedRows_lambertWNeg`,
  `Papers.arxiv_2211_01209.exists_isCoveringArray_fixedRows_exp_log`,
  `Papers.arxiv_2211_01209.fixedRowLLLParam`,
  `Papers.arxiv_2211_01209.one_le_fixedRows_lll_lambda`,
  `Papers.arxiv_2211_01209.exists_isCoveringArray_fixedRows_lll_lambertWNeg`,
  `Papers.arxiv_2211_01209.exists_isCoveringArray_fixedRows_lll_exp_log`.

## Source correspondence

Source file: `ex_article.tex` (`arXiv:2211.01209v2`):
- Section 5, Lemma 5.1 (lines 399–406):
  `measureReal_iInter_compl_pos_of_symmetric_lll`, `exists_notMem_of_symmetric_lll`.
- Section 5, Equation (5.1) and proof of Theorem 5.2 (lines 408–436):
  `subsetUncoveredEvent`, `uniformArrayMeasure_real_subsetUncoveredEvent_le`,
  `choose_sub_lt_choose`, `card_overlapping_tSubsets_eq`, `tSubsetOverlapDigraph`,
  `isEventDependencyDigraph_subsetUncoveredEvent`,
  `exists_isCoveringArray_of_lll_binomialSum_le_one`,
  `coveringArrayNumber_le_of_lll_binomialSum_le_one`.
- Section 5, Theorem 5.2, Corollary 5.3, and SLJ comparison (lines 413–448):
  `lllLambertArg`, `lllLambertArg_mem_Ioo`,
  `coveringArrayNumber_le_lll_lambertWNeg`, `coveringArrayNumber_le_lll_log`,
  `lll_bound_lt_slj_bound_of_exp_mul_sub_le`,
  `exists_cols_threshold_exp_mul_choose_sub_lt_choose`.
- Section 7, Theorem 7.1, Corollary 7.2, and Local Lemma fixed-row bounds (lines 824–881):
  `fixedRowParam`, `fixedRows_lambertArg_mem_Ioo`, `one_le_fixedRows_lambda_of_lt`,
  `exists_isCoveringArray_fixedRows_lambertWNeg`, `exists_isCoveringArray_fixedRows_exp_log`,
  `fixedRowLLLParam`, `fixedRows_lll_lambertArg_mem_Ioo`, `one_le_fixedRows_lll_lambda`,
  `exists_isCoveringArray_fixedRows_lll_lambertWNeg`,
  `exists_isCoveringArray_fixedRows_lll_exp_log`.

## Formalization Notes

- **Standing alphabet hypothesis $2 \le v$ in Theorem 5.2, Corollary 5.3, Theorem 7.1, Corollary
  7.2, and Section 7 LLL bounds (`ex_article.tex`, lines 414, 443, 830, 864, 877–881)**:
  Lemma 3.1 (line 163) and Corollary 4.3 (line 366) explicitly assume $2 \le v$, whereas Theorem
  4.1 (line 242) omits repeating $2 \le v$ and Sections 5 and 7 inherit their parameters "as in
  Theorem 4.1". At $v = 1$, $p = 1$, so $\log(1 - p) = \log 0$ is undefined on $\mathbb{R}$ (and
  the totalized LLL bounds collapse to $0 < \lambda \le \mathsf{CAN}_\lambda(t, k, 1)$ for all
  $\lambda \ge 1$ and $t \le k$; `lll_bounds_lt_coveringArrayNumber_at_alphabet_one`), while
  $1 - 2p = -1 < 0$ makes $\sqrt{1 / (1 - 2p)} = \sqrt{-1}$ undefined on $\mathbb{R}$ and makes
  `fixedRowParam` and `fixedRowLLLParam` vanish identically (`fixedRowParam_at_alphabet_one`).
  Accordingly, all closed-form LLL and fixed-row theorems in this module explicitly retain
  `(hv : 2 ≤ v)`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2211_01209

/-! ### 1. Symmetric Lovász Local Lemma on Finite Event Families -/

section SymmetricLLL

/-- Symmetric Lovász local lemma for a finite family of $m$ events $A_0, \ldots, A_{m - 1}$ in an
arbitrary probability space: if each event $A_i$ is measurable, has probability at most $p$, and is
independent of the $\sigma$-algebra generated by all other events outside a set $S \not\ni i$ of
cardinality at most $d$, and if $e p (d + 1) \le 1$, then $\bigcap_i A_i^c$ has strictly positive
probability. -/
theorem measureReal_iInter_compl_pos_of_symmetric_lll {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m d : ℕ} {A : Fin m → Set Ω} {p : ℝ}
    (hmeas : ∀ i, MeasurableSet (A i)) (hp : ∀ i, P.real (A i) ≤ p)
    (hindep : ∀ i, ∃ S : Finset (Fin m), i ∉ S ∧ S.card ≤ d ∧
      Indep (MeasurableSpace.generateFrom {A i})
        (MeasurableSpace.generateFrom (A '' {j | j ≠ i ∧ j ∉ S})) P)
    (hcrit : Real.exp 1 * p * ((d : ℝ) + 1) ≤ 1) :
    0 < P.real (⋂ i : Fin m, (A i)ᶜ) := by
  let S : Fin m → Finset (Fin m) := fun i ↦ (hindep i).choose
  have hS := fun i ↦ (hindep i).choose_spec
  let D : Digraph (Fin m) := ⟨fun i j ↦ j ∈ S i⟩
  have hD : IsEventDependencyDigraph D A P :=
    isEventDependencyDigraph_iff.mpr ⟨hmeas, fun i ↦ (hS i).2.2⟩
  have hdeg : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      (D.outNeighborFinsetIn Finset.univ i).card ≤ d := fun i _ ↦
    (Finset.card_le_card fun _ hj ↦ (Digraph.mem_outNeighborFinsetIn.mp hj).2.2).trans (hS i).2.1
  simpa using symmetric_lovasz_local_lemma_exp_pos hD (J := Finset.univ)
    (fun i _ ↦ hp i) hdeg hcrit

/-- Sample-point existence form of the symmetric Lovász local lemma for $m$ events under
$e p (d + 1) \le 1$. -/
theorem exists_notMem_of_symmetric_lll {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m d : ℕ} {A : Fin m → Set Ω} {p : ℝ}
    (hmeas : ∀ i, MeasurableSet (A i)) (hp : ∀ i, P.real (A i) ≤ p)
    (hindep : ∀ i, ∃ S : Finset (Fin m), i ∉ S ∧ S.card ≤ d ∧
      Indep (MeasurableSpace.generateFrom {A i})
        (MeasurableSpace.generateFrom (A '' {j | j ≠ i ∧ j ∉ S})) P)
    (hcrit : Real.exp 1 * p * ((d : ℝ) + 1) ≤ 1) :
    ∃ ω : Ω, ∀ i : Fin m, ω ∉ A i := by
  have hpos := measureReal_iInter_compl_pos_of_symmetric_lll hmeas hp hindep hcrit
  obtain ⟨ω, hω⟩ := nonempty_of_measureReal_ne_zero hpos.ne'
  exact ⟨ω, fun i ↦ Set.mem_iInter.mp hω i⟩

end SymmetricLLL

/-! ### 2. Column-Subset Uncovered Events, Overlap Count, and Local Lemma Criterion -/

section SubsetEventsAndCriterion

/-- Bad event associated with a $t$-element column subset $S \subseteq \mathrm{Fin}\;k$: the set of
$N \times k$ arrays $A$ over `Fin v` in which at least one of the $v^t$ value assignments
$x : S \to \mathrm{Fin}\;v$ is not $\lambda$-covered. -/
def subsetUncoveredEvent (N lam : ℕ) {t k v : ℕ}
    (S : {S : Finset (Fin k) // S.card = t}) : Set (Fin N → Fin k → Fin v) :=
  {A | ∃ x : S.1 → Fin v, ¬ IsCovered lam A ⟨S, x⟩}

/-- Definitional unfolding of `subsetUncoveredEvent`. -/
lemma subsetUncoveredEvent_def (N lam : ℕ) {t k v : ℕ}
    (S : {S : Finset (Fin k) // S.card = t}) :
    subsetUncoveredEvent N lam S =
      {A | ∃ x : S.1 → Fin v, ¬ IsCovered lam A ⟨S, x⟩} := by rfl

/-- Membership characterization for `subsetUncoveredEvent`. -/
@[grind =]
theorem mem_subsetUncoveredEvent {N lam t k v : ℕ}
    {S : {S : Finset (Fin k) // S.card = t}} {A : Fin N → Fin k → Fin v} :
    A ∈ subsetUncoveredEvent N lam S ↔ ∃ x : S.1 → Fin v, ¬ IsCovered lam A ⟨S, x⟩ := by rfl

/-- An array $A$ is a covering array $\mathsf{CA}_\lambda(N; t, k, v)$ if and only if none of the
column-subset bad events `subsetUncoveredEvent N lam S` occur at $A$. -/
theorem isCoveringArray_iff_forall_notMem_subsetUncoveredEvent {N lam t k v : ℕ}
    {A : Fin N → Fin k → Fin v} :
    IsCoveringArray lam t A ↔
      ∀ S : {S : Finset (Fin k) // S.card = t}, A ∉ subsetUncoveredEvent N lam S := by
  rw [isCoveringArray_iff_forall_interaction]
  exact ⟨fun h S ⟨x, hx⟩ ↦ hx (h ⟨S, x⟩), fun h ⟨S, x⟩ ↦ by_contra fun hx ↦ h S ⟨x, hx⟩⟩

/-- Union bound on the probability of `subsetUncoveredEvent N lam S` under `uniformArrayMeasure`:
for $t \le k$ and $1 \le v$, the probability that a fixed $t$-column subset $S$ has some
interaction covered fewer than $\lambda$ times is at most
$v^t \cdot \mathrm{binomialFailureSum}\;N\;\lambda\;(\mathrm{interactionProb}\;t\;v)$. -/
theorem uniformArrayMeasure_real_subsetUncoveredEvent_le {N lam t k v : ℕ}
    (htk : t ≤ k) (hv : 1 ≤ v) (S : {S : Finset (Fin k) // S.card = t}) :
    (uniformArrayMeasure N k v).real (subsetUncoveredEvent N lam S) ≤
      (v : ℝ) ^ t * binomialFailureSum N lam (interactionProb t v) := by
  let μ := uniformArrayMeasure N k v
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_uniformArrayMeasure hv
  have hunion : subsetUncoveredEvent N lam S =
      ⋃ x : S.1 → Fin v, {A : Fin N → Fin k → Fin v | ¬ IsCovered lam A ⟨S, x⟩} := by
    ext A; simp [subsetUncoveredEvent_def]
  have hcard : Fintype.card (S.1 → Fin v) = v ^ t := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, S.2]
  rw [hunion]
  refine (measureReal_iUnion_fintype_le _).trans_eq ?_
  have hterm (x : S.1 → Fin v) :
      μ.real {A : Fin N → Fin k → Fin v | ¬ IsCovered lam A ⟨S, x⟩} =
        binomialFailureSum N lam (interactionProb t v) := by
    rw [uniformArrayMeasure_real_not_isCovered_eq htk hv ⟨S, x⟩,
      binomialFailureSum_def, interactionProb_def]
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_const, Finset.card_univ, hcard,
    nsmul_eq_mul, Nat.cast_pow]

private lemma card_tSubsets_eq {t k : ℕ} :
    Fintype.card {S : Finset (Fin k) // S.card = t} = k.choose t := by
  let e : {S : Finset (Fin k) // S.card = t} ≃ ((Finset.univ : Finset (Fin k)).powersetCard t) :=
    { toFun := fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
      invFun := fun S ↦ ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

private lemma card_disjoint_tSubsets_eq {t k : ℕ} (S : {S : Finset (Fin k) // S.card = t}) :
    (Finset.univ.filter fun T : {S : Finset (Fin k) // S.card = t} ↦
      Disjoint S.1 T.1).card = (k - t).choose t := by
  have hbij : (Finset.univ.filter fun T : {S : Finset (Fin k) // S.card = t} ↦
      Disjoint S.1 T.1).card = ((S.1ᶜ : Finset (Fin k)).powersetCard t).card := by
    refine Finset.card_bij (fun T _ ↦ T.1) (fun T hT ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun U hU ↦ ?_)
    · refine Finset.mem_powersetCard.mpr ⟨fun c hc ↦ Finset.mem_compl.mpr ?_, T.2⟩
      exact Finset.disjoint_left.mp (Finset.mem_filter.mp hT).2.symm hc
    · obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hU
      refine ⟨⟨U, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact Finset.disjoint_right.mpr fun c hcU ↦ Finset.mem_compl.mp (hsub hcU)
  rw [hbij, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, S.2]

/-- For $1 \le t \le k$, strictly fewer $t$-subsets lie in the $(k - t)$-element complement of a
$t$-subset than in all $k$ columns: $\binom{k - t}{t} < \binom{k}{t}$. -/
theorem choose_sub_lt_choose {t k : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) :
    (k - t).choose t < k.choose t := by
  obtain ⟨S₀, _, hS₀⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin k))) (by simpa using htk)
  let S : {S : Finset (Fin k) // S.card = t} := ⟨S₀, hS₀⟩
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset {S : Finset (Fin k) // S.card = t})) (p := fun T ↦ Disjoint S.1 T.1)
  rw [Finset.card_univ, card_tSubsets_eq, card_disjoint_tSubsets_eq S] at hpart
  have hne : S.1.Nonempty := Finset.card_pos.mp (by omega)
  have hS_mem : S ∈ Finset.univ.filter
      (fun T : {S : Finset (Fin k) // S.card = t} ↦ ¬ Disjoint S.1 T.1) := by simp [hne.ne_empty]
  have hpos := Finset.card_pos.mpr ⟨S, hS_mem⟩
  omega

/-- Exact count of distinct $t$-column subsets sharing at least one column with $S$ ($1 \le t$):
$|\{T \ne S \mid S \cap T \ne \emptyset\}| = \binom{k}{t} - \binom{k - t}{t} - 1$. -/
theorem card_overlapping_tSubsets_eq {t k : ℕ} (ht : 1 ≤ t)
    (S : {S : Finset (Fin k) // S.card = t}) :
    (Finset.univ.filter fun T : {S : Finset (Fin k) // S.card = t} ↦
      T ≠ S ∧ ¬ Disjoint S.1 T.1).card = k.choose t - (k - t).choose t - 1 := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset {S : Finset (Fin k) // S.card = t})) (p := fun T ↦ Disjoint S.1 T.1)
  rw [Finset.card_univ, card_tSubsets_eq, card_disjoint_tSubsets_eq S] at hpart
  have hne : S.1.Nonempty := Finset.card_pos.mp (by omega)
  have hS_mem : S ∈ Finset.univ.filter
      (fun T : {S : Finset (Fin k) // S.card = t} ↦ ¬ Disjoint S.1 T.1) := by simp [hne.ne_empty]
  have herase : (Finset.univ.filter fun T : {S : Finset (Fin k) // S.card = t} ↦
      T ≠ S ∧ ¬ Disjoint S.1 T.1) =
        (Finset.univ.filter fun T ↦ ¬ Disjoint S.1 T.1).erase S := by
    ext T; simp [and_comm]
  have hpos := Finset.card_pos.mpr ⟨S, hS_mem⟩
  rw [herase, Finset.card_erase_of_mem hS_mem]
  omega

/-- Column-overlap digraph on $t$-element subsets of `Fin k`, with an arc from `S` to `T` whenever
`S` and `T` share at least one column. -/
def tSubsetOverlapDigraph (t k : ℕ) : Digraph {S : Finset (Fin k) // S.card = t} where
  Adj S T := ¬ Disjoint S.1 T.1

/-- Definitional unfolding of `tSubsetOverlapDigraph`. -/
lemma tSubsetOverlapDigraph_def (t k : ℕ) :
    tSubsetOverlapDigraph t k = ⟨fun S T ↦ ¬ Disjoint S.1 T.1⟩ := by rfl

/-- Adjacency characterization for `tSubsetOverlapDigraph`. -/
@[simp, grind =]
theorem tSubsetOverlapDigraph_adj {t k : ℕ}
    {S T : {S : Finset (Fin k) // S.card = t}} :
    (tSubsetOverlapDigraph t k).Adj S T ↔ ¬ Disjoint S.1 T.1 := by rfl

/-- Exact out-degree of every vertex in `tSubsetOverlapDigraph t k` ($1 \le t$). -/
theorem card_outNeighborFinsetIn_tSubsetOverlapDigraph {t k : ℕ} (ht : 1 ≤ t)
    (S : {S : Finset (Fin k) // S.card = t}) :
    ((tSubsetOverlapDigraph t k).outNeighborFinsetIn Finset.univ S).card =
      k.choose t - (k - t).choose t - 1 := by
  have heq : (tSubsetOverlapDigraph t k).outNeighborFinsetIn Finset.univ S =
      Finset.univ.filter fun T : {S : Finset (Fin k) // S.card = t} ↦
        T ≠ S ∧ ¬ Disjoint S.1 T.1 := by ext T; simp [Digraph.mem_outNeighborFinsetIn]
  rw [heq, card_overlapping_tSubsets_eq ht S]

private lemma measurableSet_blockSigma_subsetUncoveredEvent {N lam t k v : ℕ}
    (S : {S : Finset (Fin k) // S.card = t}) :
    MeasurableSet[TauCeti.Probability.blockSigma
      (fun (c : Fin k) (A : Fin N → Fin k → Fin v) ↦ fun r : Fin N ↦ A r c)
      (S.1 : Set (Fin k))] (subsetUncoveredEvent N lam S) := by
  let Ξ : Fin k → (Fin N → Fin k → Fin v) → (Fin N → Fin v) := fun c A r ↦ A r c
  have hf := Measurable.of_comap_le
    (TauCeti.Probability.blockSigma_coe_eq_comap_finset_restrict Ξ S.1).ge
  let B : Set (S.1 → Fin N → Fin v) :=
    {C | ∃ x : S.1 → Fin v,
      ¬ lam ≤ (Finset.univ.filter fun r : Fin N ↦ ∀ c : S.1, C c r = x c).card}
  have hpre : (fun A : Fin N → Fin k → Fin v ↦ S.1.restrict fun c ↦ Ξ c A) ⁻¹' B =
      subsetUncoveredEvent N lam S := by
    ext A
    simp [B, subsetUncoveredEvent_def, isCovered_iff, coverageCount_def, rowCovers_iff, Ξ]
    rfl
  exact hpre ▸ hf (MeasurableSet.of_discrete (s := B))

/-- Under `uniformArrayMeasure N k v` ($1 \le v$), the column-overlap digraph
`tSubsetOverlapDigraph t k` is an event dependency digraph for `subsetUncoveredEvent N lam`. -/
theorem isEventDependencyDigraph_subsetUncoveredEvent {N lam t k v : ℕ} (hv : 1 ≤ v) :
    IsEventDependencyDigraph (tSubsetOverlapDigraph t k)
      (subsetUncoveredEvent N lam (v := v)) (uniformArrayMeasure N k v) :=
  isEventDependencyDigraph_of_blockSigma
    (Ξ := fun (c : Fin k) (A : Fin N → Fin k → Fin v) ↦ fun r : Fin N ↦ A r c)
    (fun _ ↦ measurable_of_finite _) (iIndepFun_col_uniformArrayMeasure hv)
    (fun S : {S : Finset (Fin k) // S.card = t} ↦ (S.1 : Set (Fin k)))
    measurableSet_blockSigma_subsetUncoveredEvent (fun _ _ _ hnd ↦ Finset.disjoint_coe.not.mp hnd)

/-- Lovász local lemma covering array existence criterion: for $1 \le t \le k$ and $1 \le v$, if
$e \bigl(\binom{k}{t} - \binom{k - t}{t}\bigr) v^t
\sum_{i = 0}^{\lambda - 1} \binom{N}{i} p^i (1 - p)^{N - i} \le 1$ with $p = 1 / v^t$, then there
exists a covering array $\mathsf{CA}_\lambda(N; t, k, v)$. -/
theorem exists_isCoveringArray_of_lll_binomialSum_le_one {N lam t k v : ℕ}
    (ht : 1 ≤ t) (htk : t ≤ k) (hv : 1 ≤ v)
    (hle : Real.exp 1 * ((k.choose t : ℝ) - ((k - t).choose t : ℝ)) * (v : ℝ) ^ t *
      binomialFailureSum N lam (interactionProb t v) ≤ 1) :
    ∃ A : Fin N → Fin k → Fin v, IsCoveringArray lam t A := by
  let _ : IsProbabilityMeasure (uniformArrayMeasure N k v) :=
    isProbabilityMeasure_uniformArrayMeasure hv
  let d : ℕ := k.choose t - (k - t).choose t - 1
  have hlt_choose : (k - t).choose t < k.choose t := choose_sub_lt_choose ht htk
  have hd_add_one : (d : ℝ) + 1 = (k.choose t : ℝ) - ((k - t).choose t : ℝ) := by
    have hd_succ : d + 1 = k.choose t - (k - t).choose t := by omega
    calc (d : ℝ) + 1 = ((d + 1 : ℕ) : ℝ) := (Nat.cast_add_one d).symm
      _ = ((k.choose t - (k - t).choose t : ℕ) : ℝ) := by rw [hd_succ]
      _ = (k.choose t : ℝ) - ((k - t).choose t : ℝ) := Nat.cast_sub hlt_choose.le
  have hcrit : Real.exp 1 * ((v : ℝ) ^ t * binomialFailureSum N lam (interactionProb t v)) *
      ((d : ℝ) + 1) ≤ 1 := by rw [hd_add_one]; linarith
  obtain ⟨A, hA⟩ := exists_forall_notMem_of_symmetric_lovasz_local_lemma
    (isEventDependencyDigraph_subsetUncoveredEvent (N := N) (lam := lam) (t := t) hv)
    (J := Finset.univ) (fun S _ ↦ uniformArrayMeasure_real_subsetUncoveredEvent_le htk hv S)
    (fun S _ ↦ (card_outNeighborFinsetIn_tSubsetOverlapDigraph ht S).le) hcrit
  exact ⟨A, isCoveringArray_iff_forall_notMem_subsetUncoveredEvent.mpr fun S ↦
    hA S (Finset.mem_univ S)⟩

/-- Upper bound $\mathsf{CAN}_\lambda(t, k, v) \le N$ from the Lovász local lemma binomial-sum
criterion $e \bigl(\binom{k}{t} - \binom{k - t}{t}\bigr) v^t
\sum_{i = 0}^{\lambda - 1} \binom{N}{i} p^i (1 - p)^{N - i} \le 1$. -/
theorem coveringArrayNumber_le_of_lll_binomialSum_le_one {N lam t k v : ℕ}
    (ht : 1 ≤ t) (htk : t ≤ k) (hv : 1 ≤ v)
    (hle : Real.exp 1 * ((k.choose t : ℝ) - ((k - t).choose t : ℝ)) * (v : ℝ) ^ t *
      binomialFailureSum N lam (interactionProb t v) ≤ 1) :
    coveringArrayNumber lam t k v ≤ N := by
  obtain ⟨_, hA⟩ := exists_isCoveringArray_of_lll_binomialSum_le_one ht htk hv hle
  exact coveringArrayNumber_le_of_isCoveringArray hA

end SubsetEventsAndCriterion

/-! ### 3. Closed-Form Lovász Local Lemma Bounds and SLJ Comparison -/

section ClosedFormLLLBounds

/-- Argument $\log(1 - p) / \bigl(e ((\binom{k}{t} - \binom{k - t}{t}) v^t a (1 - p) e)^{1 /
\lambda}\bigr)$ of $W_{-1}$ in the Lovász local lemma covering array upper bound. -/
noncomputable def lllLambertArg (t k v lam : ℕ) : ℝ :=
  Real.log (1 - interactionProb t v) /
    (Real.exp 1 * (((((k.choose t : ℝ) - ((k - t).choose t : ℝ)) * (v : ℝ) ^ t *
      sljFactor t v lam * (1 - interactionProb t v) * Real.exp 1)) ^ (1 / (lam : ℝ))))

/-- Definitional unfolding of `lllLambertArg`. -/
theorem lllLambertArg_def (t k v lam : ℕ) :
    lllLambertArg t k v lam =
      Real.log (1 - interactionProb t v) /
        (Real.exp 1 * (((((k.choose t : ℝ) - ((k - t).choose t : ℝ)) * (v : ℝ) ^ t *
          sljFactor t v lam * (1 - interactionProb t v) * Real.exp 1)) ^ (1 / (lam : ℝ)))) := by
  rfl

/-- Strict inequality $-\log(1 - p) <
\bigl((\binom{k}{t} - \binom{k - t}{t}) v^t a (1 - p) e\bigr)^{1/\lambda}$ for $2 \le t \le k$,
$2 \le v$, and $1 \le \lambda$. -/
theorem neg_log_lt_lllBase_rpow {t k v lam : ℕ} (ht : 2 ≤ t) (htk : t ≤ k) (hv : 2 ≤ v)
    (hlam : 1 ≤ lam) :
    -Real.log (1 - interactionProb t v) <
      ((((k.choose t : ℝ) - ((k - t).choose t : ℝ)) * (v : ℝ) ^ t *
        sljFactor t v lam * (1 - interactionProb t v) * Real.exp 1)) ^ (1 / (lam : ℝ)) := by
  set p := interactionProb t v
  have h1p_pos : 0 < 1 - p := one_sub_interactionProb_pos ht hv
  have hlt_choose : (k - t).choose t < k.choose t := choose_sub_lt_choose (by omega) htk
  have hD_ge_one : (1 : ℝ) ≤ (k.choose t : ℝ) - ((k - t).choose t : ℝ) := by
    have hnat : (1 : ℝ) ≤ ((k.choose t - (k - t).choose t : ℕ) : ℝ) :=
      by exact_mod_cast (show 1 ≤ k.choose t - (k - t).choose t by omega)
    exact hnat.trans_eq (Nat.cast_sub hlt_choose.le)
  have hv_ge : (1 : ℝ) ≤ (v : ℝ) ^ t := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ v))
  have hprod_ge : 1 ≤ ((k.choose t : ℝ) - ((k - t).choose t : ℝ)) * (v : ℝ) ^ t :=
    one_le_mul_of_one_le_of_one_le hD_ge_one hv_ge
  have hpow_lam : (1 - p) ^ lam ≤
      ((k.choose t : ℝ) - ((k - t).choose t : ℝ)) * (v : ℝ) ^ t *
        sljFactor t v lam * (1 - p) * Real.exp 1 := by
    have h1 : (1 - p) ^ (lam - 1) ≤
        (((k.choose t : ℝ) - ((k - t).choose t : ℝ)) * (v : ℝ) ^ t) * sljFactor t v lam :=
      (one_mul ((1 - p) ^ (lam - 1))).symm.trans_le
        (mul_le_mul hprod_ge (one_sub_pow_pred_le_sljFactor ht hv hlam)
          (pow_nonneg h1p_pos.le _) (by positivity))
    have hstep := (mul_one ((1 - p) ^ (lam - 1) * (1 - p))).symm.trans_le
      (mul_le_mul (mul_le_mul_of_nonneg_right h1 h1p_pos.le) (Real.one_le_exp zero_le_one)
        zero_le_one (mul_nonneg (mul_nonneg (by positivity) (sljFactor_pos ht hv hlam).le)
          h1p_pos.le))
    rwa [← pow_succ, show lam - 1 + 1 = lam by omega] at hstep
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam
  have hrpow_ge : 1 - p ≤
      ((((k.choose t : ℝ) - ((k - t).choose t : ℝ)) * (v : ℝ) ^ t *
        sljFactor t v lam * (1 - p) * Real.exp 1)) ^ (1 / (lam : ℝ)) := by
    have h1 := Real.rpow_le_rpow (pow_nonneg h1p_pos.le _) hpow_lam (one_div_nonneg.mpr hlam_pos.le)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul h1p_pos.le, mul_one_div_cancel hlam_pos.ne',
      Real.rpow_one] at h1
  exact (by linarith [interactionProb_le_one_fourth ht hv,
    neg_log_one_sub_interactionProb_lt_one_third ht hv] : -Real.log (1 - p) < 1 - p).trans_le
    hrpow_ge

/-- For $2 \le t \le k$, $2 \le v$, and $1 \le \lambda$,
`-Real.exp (-1) < lllLambertArg t k v lam`. -/
theorem neg_exp_neg_one_lt_lllLambertArg {t k v lam : ℕ} (ht : 2 ≤ t) (htk : t ≤ k)
    (hv : 2 ≤ v) (hlam : 1 ≤ lam) :
    -Real.exp (-1) < lllLambertArg t k v lam := by
  rw [lllLambertArg_def]
  set B := ((((k.choose t : ℝ) - ((k - t).choose t : ℝ)) * (v : ℝ) ^ t *
    sljFactor t v lam * (1 - interactionProb t v) * Real.exp 1)) ^ (1 / (lam : ℝ))
  have hlog_lt := neg_log_lt_lllBase_rpow ht htk hv hlam
  have hB_pos : 0 < B := (neg_pos.mpr (log_one_sub_interactionProb_neg ht hv)).trans hlog_lt
  rw [lt_div_iff₀ (mul_pos (Real.exp_pos 1) hB_pos)]
  have hexp_mul : -Real.exp (-1) * (Real.exp 1 * B) = -B := by
    rw [← mul_assoc, neg_mul, ← Real.exp_add]; simp
  linarith

/-- For $2 \le t \le k$, $2 \le v$, and $1 \le \lambda$, `lllLambertArg t k v lam < 0`. -/
theorem lllLambertArg_lt_zero {t k v lam : ℕ} (ht : 2 ≤ t) (htk : t ≤ k)
    (hv : 2 ≤ v) (hlam : 1 ≤ lam) :
    lllLambertArg t k v lam < 0 := by
  rw [lllLambertArg_def]
  have hB_pos := (neg_pos.mpr (log_one_sub_interactionProb_neg ht hv)).trans
    (neg_log_lt_lllBase_rpow ht htk hv hlam)
  exact div_neg_of_neg_of_pos (log_one_sub_interactionProb_neg ht hv)
    (mul_pos (Real.exp_pos 1) hB_pos)

/-- Open-interval enclosure `lllLambertArg t k v lam ∈ Set.Ioo (-Real.exp (-1)) 0` for
$2 \le t \le k$, $2 \le v$, and $1 \le \lambda$. -/
theorem lllLambertArg_mem_Ioo {t k v lam : ℕ} (ht : 2 ≤ t) (htk : t ≤ k)
    (hv : 2 ≤ v) (hlam : 1 ≤ lam) :
    lllLambertArg t k v lam ∈ Set.Ioo (-Real.exp (-1)) 0 :=
  ⟨neg_exp_neg_one_lt_lllLambertArg ht htk hv hlam, lllLambertArg_lt_zero ht htk hv hlam⟩

private lemma binomialFailureSum_le_of_mul_lt {N m : ℕ} {p : ℝ}
    (hm : 1 ≤ m) (hN : m ≤ N) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hlt : (m : ℝ) * (1 - p) < p * (N : ℝ)) :
    binomialFailureSum N (m + 1) p ≤
      (1 - p) ^ (N - m) * p ^ m * (Real.exp 1 * (N : ℝ) / (m : ℝ)) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (hm.trans hN)
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp₁
  set t₀ : ℝ := ((m : ℝ) * (1 - p)) / (p * (N : ℝ))
  have ht₀_pos : 0 < t₀ := div_pos (mul_pos hm_pos h1p_pos) (mul_pos hp₀ hN_pos)
  have ht₀_le : t₀ ≤ 1 := ((div_lt_one (mul_pos hp₀ hN_pos)).mpr hlt).le
  have hsum_mul : binomialFailureSum N (m + 1) p * t₀ ^ m ≤
      ∑ i ∈ Finset.range (m + 1), (t₀ * p) ^ i * (1 - p) ^ (N - i) * (N.choose i : ℝ) := by
    rw [binomialFailureSum_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    calc (N.choose i : ℝ) * p ^ i * (1 - p) ^ (N - i) * t₀ ^ m
        ≤ (N.choose i : ℝ) * p ^ i * (1 - p) ^ (N - i) * t₀ ^ i :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht₀_pos.le ht₀_le hi_le) (by positivity)
      _ = (t₀ * p) ^ i * (1 - p) ^ (N - i) * (N.choose i : ℝ) := by rw [mul_pow]; ring
  have hsub_full :
      (∑ i ∈ Finset.range (m + 1), (t₀ * p) ^ i * (1 - p) ^ (N - i) * (N.choose i : ℝ)) ≤
        ∑ i ∈ Finset.range (N + 1), (t₀ * p) ^ i * (1 - p) ^ (N - i) * (N.choose i : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_right hN 1)) fun _ _ _ ↦ by positivity
  have hexp_bound : (t₀ * p + (1 - p)) ^ N ≤ (1 - p) ^ N * (Real.exp 1) ^ m := by
    have hlin : t₀ * p + (1 - p) = (1 - p) * ((m : ℝ) / (N : ℝ) + 1) := by
      dsimp [t₀]; field_simp [hp₀.ne', hN_pos.ne']
    have hbase : t₀ * p + (1 - p) ≤ (1 - p) * Real.exp ((m : ℝ) / (N : ℝ)) :=
      hlin ▸ mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) h1p_pos.le
    calc (t₀ * p + (1 - p)) ^ N
        ≤ ((1 - p) * Real.exp ((m : ℝ) / (N : ℝ))) ^ N := pow_le_pow_left₀ (by positivity) hbase N
      _ = (1 - p) ^ N * Real.exp ((N : ℝ) * ((m : ℝ) / (N : ℝ))) := by
          rw [mul_pow, ← Real.exp_nat_mul]
      _ = (1 - p) ^ N * Real.exp ((m : ℝ) * 1) := by congr 2; field_simp [hN_pos.ne']
      _ = (1 - p) ^ N * (Real.exp 1) ^ m := by rw [Real.exp_nat_mul]
  have hprod_le : binomialFailureSum N (m + 1) p * t₀ ^ m ≤ (1 - p) ^ N * (Real.exp 1) ^ m :=
    (hsum_mul.trans hsub_full).trans ((add_pow (t₀ * p) (1 - p) N).symm.trans_le hexp_bound)
  rw [← le_div_iff₀ (pow_pos ht₀_pos m)] at hprod_le
  refine hprod_le.trans_eq ?_
  rw [show (1 - p) ^ N = (1 - p) ^ (N - m) * (1 - p) ^ m by rw [← pow_add, Nat.sub_add_cancel hN]]
  dsimp [t₀]
  rw [div_pow, mul_pow, mul_pow, div_pow]
  field_simp [hm_pos.ne', hN_pos.ne', hp₀.ne', h1p_pos.ne']
  ring

private lemma pow_le_pow_one_sub_of_le_one_fourth {p : ℝ} (hp₀ : 0 ≤ p) (hp₄ : p ≤ 1 / 4)
    {m : ℕ} (hm : 1 ≤ m) :
    p ^ (m + 1) ≤ (1 - p) ^ (2 * m + 3) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h1p : (3 / 4 : ℝ) ≤ 1 - p := by linarith
  have hp2 : p ^ 2 ≤ (1 - p) ^ 5 := (pow_le_pow_left₀ hp₀ hp₄ 2).trans
    ((by norm_num : (1 / 4 : ℝ) ^ 2 ≤ (3 / 4 : ℝ) ^ 5).trans
      (pow_le_pow_left₀ (by norm_num) h1p 5))
  have hpk : p ^ k' ≤ ((1 - p) ^ 2) ^ k' := pow_le_pow_left₀ hp₀
    (hp₄.trans ((by norm_num : (1 / 4 : ℝ) ≤ (3 / 4 : ℝ) ^ 2).trans
      (pow_le_pow_left₀ (by norm_num) h1p 2))) k'
  calc p ^ (k' + 1 + 1) = p ^ 2 * p ^ k' := by ring
    _ ≤ (1 - p) ^ 5 * ((1 - p) ^ 2) ^ k' := mul_le_mul hp2 hpk (pow_nonneg hp₀ _) (by positivity)
    _ = (1 - p) ^ (2 * (k' + 1) + 3) := by rw [← pow_mul, ← pow_add]; congr 1; omega

/-- **Lovász local lemma closed-form upper bound on $\mathsf{CAN}_\lambda(t, k, v)$**: for
$2 \le t \le k$, $2 \le v$, and $1 \le \lambda$,
$\mathsf{CAN}_\lambda(t, k, v) \le \frac{\lambda}{\log(1 - p)}
W_{-1}(\mathrm{lllLambertArg}\;t\;k\;v\;\lambda)$ (without the $+ 1$ additive term). -/
theorem coveringArrayNumber_le_lll_lambertWNeg {t k v lam : ℕ}
    (ht : 2 ≤ t) (htk : t ≤ k) (hv : 2 ≤ v) (hlam : 1 ≤ lam) :
    (coveringArrayNumber lam t k v : ℝ) ≤
      ((lam : ℝ) / Real.log (1 - interactionProb t v)) *
        Real.lambertWNeg (lllLambertArg t k v lam) := by
  set p := interactionProb t v
  have hp_pos : 0 < p := interactionProb_pos (by omega)
  have hp₄ : p ≤ 1 / 4 := interactionProb_le_one_fourth ht hv
  have hp_lt_one : p < 1 := interactionProb_lt_one ht hv
  have h1p_pos : 0 < 1 - p := one_sub_interactionProb_pos ht hv
  have h1p_lt_one : 1 - p < 1 := by linarith
  have hlog_neg : Real.log (1 - p) < 0 := log_one_sub_interactionProb_neg ht hv
  have hlt_choose : (k - t).choose t < k.choose t := choose_sub_lt_choose (by omega) htk
  set D : ℝ := (k.choose t : ℝ) - ((k - t).choose t : ℝ)
  have hD_pos : 0 < D := sub_pos.mpr (by exact_mod_cast hlt_choose)
  have hv_pos : (0 : ℝ) < (v : ℝ) ^ t := pow_pos (by exact_mod_cast (by omega : 0 < v)) t
  have hslj_pos : 0 < sljFactor t v lam := sljFactor_pos ht hv hlam
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam
  set R : ℝ := ((lam : ℝ) / Real.log (1 - p)) * Real.lambertWNeg (lllLambertArg t k v lam)
  have harg_gt := neg_exp_neg_one_lt_lllLambertArg ht htk hv hlam
  have harg_lt := lllLambertArg_lt_zero ht htk hv hlam
  have hW_lt : Real.lambertWNeg (lllLambertArg t k v lam) < -1 :=
    Real.lambertWNeg_lt_neg_one harg_gt harg_lt
  have hR_gt_div : ((lam : ℝ) * (1 - p)) / p < R := by
    have hdiv_gt : (1 - p) / p < 1 / (-Real.log (1 - p)) := by
      simpa [one_div_div] using one_div_lt_one_div_of_lt (neg_pos.mpr hlog_neg)
        (neg_log_one_sub_interactionProb_lt_div ht hv)
    have hR_eq : R = (lam : ℝ) * (1 / (-Real.log (1 - p))) *
        (-Real.lambertWNeg (lllLambertArg t k v lam)) := by dsimp [R]; ring
    rw [hR_eq]
    calc ((lam : ℝ) * (1 - p)) / p = (lam : ℝ) * ((1 - p) / p) * 1 := by ring
      _ < (lam : ℝ) * (1 / (-Real.log (1 - p))) * 1 :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hdiv_gt hlam_pos) zero_lt_one
      _ < (lam : ℝ) * (1 / (-Real.log (1 - p))) *
            (-Real.lambertWNeg (lllLambertArg t k v lam)) :=
          mul_lt_mul_of_pos_left (by linarith)
            (mul_pos hlam_pos (one_div_pos.mpr (neg_pos.mpr hlog_neg)))
  have hR_gt_three_lam : 3 * (lam : ℝ) < R := by
    have h3 : (3 : ℝ) ≤ (1 - p) / p := (le_div_iff₀ hp_pos).mpr (by linarith)
    exact ((mul_comm (3 : ℝ) (lam : ℝ)).trans_le
      ((mul_le_mul_of_nonneg_left h3 hlam_pos.le).trans_eq (by ring))).trans_lt hR_gt_div
  have hR_pos : 0 < R := by linarith
  set N : ℕ := Nat.floor R
  have hN_le_R : (N : ℝ) ≤ R := Nat.floor_le hR_pos.le
  have hR_lt_N_succ : R < (N : ℝ) + 1 := Nat.lt_floor_add_one R
  have hlam_le_N : lam ≤ N := by
    have h1 : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
    exact (Nat.cast_lt.mp (show (lam : ℝ) < (N : ℝ) by linarith)).le
  set M : ℝ := D * (v : ℝ) ^ t * sljFactor t v lam * (1 - p) * Real.exp 1
  have hM_pos : 0 < M := by positivity
  set a₀ : ℝ := M * (Real.exp 1 / (lam : ℝ)) ^ lam
  have ha₀_pos : 0 < a₀ := by positivity
  have hz_eq : (1 / (lam : ℝ)) * (1 / a₀) ^ (1 / (lam : ℝ)) * Real.log (1 - p) =
      lllLambertArg t k v lam := by
    have hdiv_a₀ : 1 / a₀ = M⁻¹ * ((lam : ℝ) / Real.exp 1) ^ lam := by
      dsimp [a₀]
      rw [one_div, mul_inv, ← inv_pow, inv_div]
    have hrpow_a₀ : (1 / a₀) ^ (1 / (lam : ℝ)) =
        (M ^ (1 / (lam : ℝ)))⁻¹ * ((lam : ℝ) / Real.exp 1) := by
      rw [hdiv_a₀, Real.mul_rpow (inv_nonneg.mpr hM_pos.le) (by positivity),
        Real.inv_rpow hM_pos.le, ← Real.rpow_natCast ((lam : ℝ) / Real.exp 1),
        ← Real.rpow_mul (by positivity), mul_one_div_cancel hlam_pos.ne', Real.rpow_one]
    rw [hrpow_a₀, lllLambertArg_def]
    dsimp [M, D, p]
    field_simp [hlam_pos.ne', (Real.exp_pos 1).ne', (Real.rpow_pos_of_pos hM_pos _).ne']
  have hroot_eq : Real.exp 1 * D * (v : ℝ) ^ t *
      (sljFactor t v lam * (1 - p) ^ (R + 1) * (Real.exp 1 * R / (lam : ℝ)) ^ lam) = 1 := by
    have heq := mul_rpow_eq_of_eq_lambertWNeg ha₀_pos h1p_pos h1p_lt_one hlam_pos zero_lt_one
      (hz_eq.symm ▸ harg_gt) (by rw [hz_eq])
    rw [Real.rpow_natCast] at heq
    have hp1 : (1 - p) * (1 - p) ^ R = (1 - p) ^ (R + 1) := by
      rw [Real.rpow_add h1p_pos, Real.rpow_one, mul_comm]
    have hpow_R : (Real.exp 1 / (lam : ℝ)) ^ lam * R ^ lam =
        (Real.exp 1 * R / (lam : ℝ)) ^ lam := by rw [← mul_pow]; congr 1; ring
    have hrewrite : a₀ * (1 - p) ^ R * R ^ lam = Real.exp 1 * D * (v : ℝ) ^ t *
        (sljFactor t v lam * (1 - p) ^ (R + 1) * (Real.exp 1 * R / (lam : ℝ)) ^ lam) := by
      dsimp [a₀, M]
      calc D * (v : ℝ) ^ t * sljFactor t v lam * (1 - p) * Real.exp 1 *
            (Real.exp 1 / (lam : ℝ)) ^ lam * (1 - p) ^ R * R ^ lam
          = Real.exp 1 * D * (v : ℝ) ^ t * (sljFactor t v lam * ((1 - p) * (1 - p) ^ R) *
              ((Real.exp 1 / (lam : ℝ)) ^ lam * R ^ lam)) := by ring
        _ = _ := by rw [hp1, hpow_R]
    exact hrewrite ▸ heq
  have hbsum_le : binomialFailureSum N lam p ≤
      sljFactor t v lam * (1 - p) ^ (R + 1) * (Real.exp 1 * R / (lam : ℝ)) ^ lam := by
    rcases eq_or_lt_of_le hlam with rfl | hlam_gt
    · rw [binomialFailureSum_one, sljFactor_one ht hv, Nat.cast_one, div_one, pow_one, one_mul]
      have hexp_ge : (1 - p) ^ (N + 2) ≤ (1 - p) ^ (R + 1) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge h1p_pos h1p_lt_one.le (by push_cast; linarith)
      have heR : (6 : ℝ) ≤ Real.exp 1 * R := by
        have he_gt2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
        push_cast at hR_gt_three_lam; nlinarith
      have h1p_sq : (9 / 16 : ℝ) ≤ (1 - p) ^ 2 :=
        (by norm_num : (9 / 16 : ℝ) = (3 / 4 : ℝ) ^ 2).trans_le
          (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
      have hfac_ge_one : 1 ≤ (1 - p) ^ 2 * (Real.exp 1 * R) := by nlinarith
      calc (1 - p) ^ N ≤ (1 - p) ^ N * ((1 - p) ^ 2 * (Real.exp 1 * R)) :=
            (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left hfac_ge_one (by positivity))
        _ = (1 - p) ^ (N + 2) * (Real.exp 1 * R) := by rw [pow_add]; ring
        _ ≤ (1 - p) ^ (R + 1) * (Real.exp 1 * R) :=
            mul_le_mul_of_nonneg_right hexp_ge (by positivity)
    · obtain ⟨m, rfl⟩ : ∃ m, lam = m + 1 := ⟨lam - 1, by omega⟩
      have hm : 1 ≤ m := by omega
      have hm_le_N : m ≤ N := by omega
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hm_mul_lt : (m : ℝ) * (1 - p) < p * (N : ℝ) := by
        have h1 := mul_lt_mul_of_pos_left (hR_gt_div.trans hR_lt_N_succ) hp_pos
        rw [mul_div_cancel₀ _ hp_pos.ne'] at h1; push_cast at h1; linarith
      have hstep1 := binomialFailureSum_le_of_mul_lt hm hm_le_N hp_pos hp_lt_one hm_mul_lt
      have hratio_e : (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ m ≤ Real.exp 1 := by
        have h1 : ((m + 1 : ℕ) : ℝ) / (m : ℝ) = 1 / (m : ℝ) + 1 := by
          push_cast; field_simp [hm_pos.ne']; ring
        calc (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ m
            ≤ (Real.exp (1 / (m : ℝ))) ^ m :=
              h1 ▸ pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) m
          _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_one_div_cancel hm_pos.ne']
      have hpow_m_le : (Real.exp 1 * (N : ℝ) / (m : ℝ)) ^ m ≤
          Real.exp 1 * (Real.exp 1 * R / ((m + 1 : ℕ) : ℝ)) ^ m := by
        have hNR : (Real.exp 1 * (N : ℝ) / (m : ℝ)) ^ m ≤ (Real.exp 1 * R / (m : ℝ)) ^ m :=
          pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hN_le_R (Real.exp_pos 1).le) hm_pos.le) m
        have hsplit : (Real.exp 1 * R / (m : ℝ)) ^ m = (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ m *
            (Real.exp 1 * R / ((m + 1 : ℕ) : ℝ)) ^ m := by
          rw [← mul_pow]; congr 1; field_simp [hm_pos.ne', hm1_pos.ne']
        exact hNR.trans (hsplit ▸ mul_le_mul_of_nonneg_right hratio_e (by positivity))
      have heR_ge : Real.exp 1 * ((1 - p) / p) ≤ Real.exp 1 * R / ((m + 1 : ℕ) : ℝ) := by
        have hdiv : (1 - p) / p < R / ((m + 1 : ℕ) : ℝ) := (lt_div_iff₀ hm1_pos).mpr
          (by linarith [show (1 - p) / p * ((m + 1 : ℕ) : ℝ) =
            ((m + 1 : ℕ) : ℝ) * (1 - p) / p by ring])
        exact (mul_le_mul_of_nonneg_left hdiv.le (Real.exp_pos 1).le).trans_eq (by ring)
      have hexp_N2 : (1 - p) ^ (N - m) * (1 - p) ^ (m + 2) ≤ (1 - p) ^ (R + 1) := by
        rw [← pow_add, show (N - m) + (m + 2) = N + 2 by omega, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge h1p_pos h1p_lt_one.le (by push_cast; linarith)
      have hslj_ge : (1 - p) ^ m ≤ sljFactor t v (m + 1) := by
        simpa using one_sub_pow_pred_le_sljFactor (lam := m + 1) ht hv (by omega)
      have hp_pow_le : (1 - p) ^ (N - m) * p ^ m ≤
          sljFactor t v (m + 1) * (1 - p) ^ (R + 1) * ((1 - p) / p) := by
        have hdiv_p : p ^ m ≤ (1 - p) ^ m * (1 - p) ^ (m + 2) * ((1 - p) / p) := by
          rw [← mul_div_assoc, le_div_iff₀ hp_pos]
          refine (pow_succ p m).symm.trans_le
            ((pow_le_pow_one_sub_of_le_one_fourth hp_pos.le hp₄ hm).trans_eq ?_)
          rw [← pow_add, ← pow_succ]; congr 1; omega
        calc (1 - p) ^ (N - m) * p ^ m
            ≤ (1 - p) ^ (N - m) * ((1 - p) ^ m * (1 - p) ^ (m + 2) * ((1 - p) / p)) :=
              mul_le_mul_of_nonneg_left hdiv_p (pow_nonneg h1p_pos.le _)
          _ = (1 - p) ^ m * ((1 - p) ^ (N - m) * (1 - p) ^ (m + 2)) * ((1 - p) / p) := by ring
          _ ≤ sljFactor t v (m + 1) * (1 - p) ^ (R + 1) * ((1 - p) / p) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hslj_ge hexp_N2 (by positivity) (sljFactor_pos ht hv (by omega)).le)
                (div_nonneg h1p_pos.le hp_pos.le)
      calc binomialFailureSum N (m + 1) p
          ≤ (sljFactor t v (m + 1) * (1 - p) ^ (R + 1) * ((1 - p) / p)) *
              (Real.exp 1 * (Real.exp 1 * R / ((m + 1 : ℕ) : ℝ)) ^ m) :=
            hstep1.trans (mul_le_mul hp_pow_le hpow_m_le (by positivity) (by positivity))
        _ = sljFactor t v (m + 1) * (1 - p) ^ (R + 1) *
              ((Real.exp 1 * ((1 - p) / p)) * (Real.exp 1 * R / ((m + 1 : ℕ) : ℝ)) ^ m) := by ring
        _ ≤ sljFactor t v (m + 1) * (1 - p) ^ (R + 1) *
              ((Real.exp 1 * R / ((m + 1 : ℕ) : ℝ)) *
                (Real.exp 1 * R / ((m + 1 : ℕ) : ℝ)) ^ m) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right heR_ge (by positivity)) (by positivity)
        _ = sljFactor t v (m + 1) * (1 - p) ^ (R + 1) *
              (Real.exp 1 * R / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) := by rw [pow_succ']
  have hlll_le_one : Real.exp 1 * D * (v : ℝ) ^ t * binomialFailureSum N lam p ≤ 1 :=
    (mul_le_mul_of_nonneg_left hbsum_le (by positivity)).trans_eq hroot_eq
  exact (Nat.cast_le.mpr
    (coveringArrayNumber_le_of_lll_binomialSum_le_one (by omega) htk (by omega)
      hlll_le_one)).trans hN_le_R

/-- **$W_{-1}$-free logarithmic Lovász local lemma upper bound on $\mathsf{CAN}_\lambda(t, k, v)$**:
for $2 \le t \le k$, $2 \le v$, and $1 \le \lambda$, applying the Alzahrani--Salem lower bound on
$W_{-1}$ eliminates the Lambert $W$ function in `coveringArrayNumber_le_lll_lambertWNeg`. -/
theorem coveringArrayNumber_le_lll_log {t k v lam : ℕ}
    (ht : 2 ≤ t) (htk : t ≤ k) (hv : 2 ≤ v) (hlam : 1 ≤ lam) :
    (coveringArrayNumber lam t k v : ℝ) ≤
      ((lam : ℝ) * Real.exp 1 /
        ((Real.exp 1 - 1) * Real.log (1 / (1 - interactionProb t v)))) *
        (1 + Real.log (1 + (((((k.choose t : ℝ) - ((k - t).choose t : ℝ)) * (v : ℝ) ^ t *
          sljFactor t v lam * (1 - interactionProb t v) * Real.exp 1)) ^ (1 / (lam : ℝ))) /
          Real.log (1 / (1 - interactionProb t v)))) := by
  set p := interactionProb t v
  set L := Real.log (1 / (1 - p))
  set B := ((((k.choose t : ℝ) - ((k - t).choose t : ℝ)) * (v : ℝ) ^ t *
    sljFactor t v lam * (1 - p) * Real.exp 1)) ^ (1 / (lam : ℝ))
  have hL_eq : L = -Real.log (1 - p) := by dsimp [L]; rw [one_div, Real.log_inv]
  have hL_pos : 0 < L := hL_eq ▸ neg_pos.mpr (log_one_sub_interactionProb_neg ht hv)
  have hBL : L < B := hL_eq ▸ neg_log_lt_lllBase_rpow ht htk hv hlam
  have harg_eq : lllLambertArg t k v lam = -L / (Real.exp 1 * B) := by
    rw [lllLambertArg_def, hL_eq, neg_neg]
  refine (coveringArrayNumber_le_lll_lambertWNeg ht htk hv hlam).trans ?_
  rw [show ((lam : ℝ) / Real.log (1 - p)) * Real.lambertWNeg (lllLambertArg t k v lam) =
      (lam : ℝ) * (-(Real.lambertWNeg (-L / (Real.exp 1 * B))) / L) by rw [harg_eq, hL_eq]; ring]
  exact (mul_le_mul_of_nonneg_left (lambertWNeg_div_neg_log_le_alzahrani hL_pos hBL)
    (Nat.cast_nonneg lam)).trans_eq (by ring)

/-- At alphabet size $v = 1$, $p = 1$, so $\log(1 - p) = \log 0$ is undefined on $\mathbb{R}$ and
both totalized Lovász local lemma bounds evaluate to
$0 < \lambda \le \mathsf{CAN}_\lambda(t, k, 1)$ for every $t \le k$ and $\lambda \ge 1$. -/
theorem lll_bounds_lt_coveringArrayNumber_at_alphabet_one {t k lam : ℕ}
    (htk : t ≤ k) (hlam : 1 ≤ lam) :
    ((lam : ℝ) / Real.log (1 - interactionProb t 1)) *
        Real.lambertWNeg (lllLambertArg t k 1 lam) < (coveringArrayNumber lam t k 1 : ℝ) ∧
      ((lam : ℝ) * Real.exp 1 /
          ((Real.exp 1 - 1) * Real.log (1 / (1 - interactionProb t 1)))) *
          (1 + Real.log (1 + (((((k.choose t : ℝ) - ((k - t).choose t : ℝ)) * (1 : ℝ) ^ t *
            sljFactor t 1 lam * (1 - interactionProb t 1) * Real.exp 1)) ^ (1 / (lam : ℝ))) /
            Real.log (1 / (1 - interactionProb t 1)))) <
        (coveringArrayNumber lam t k 1 : ℝ) := by
  have hp : interactionProb t 1 = 1 := by simp [interactionProb_def]
  have hcan : 1 ≤ coveringArrayNumber lam t k 1 := by
    have hmul := mul_pow_le_coveringArrayNumber lam htk (by norm_num : 1 ≤ 1)
    rw [one_pow, mul_one] at hmul
    exact hlam.trans hmul
  constructor <;> · simp [hp]; omega

/-- Whenever $e \bigl(\binom{k}{t} - \binom{k - t}{t}\bigr) \le \binom{k}{t}$, the closed-form
Lovász local lemma bound is strictly smaller than the Stein--Lovász--Johnson $W_{-1}$ upper bound
$1 + \frac{\lambda}{\log(1 - p)} W_{-1}(\mathrm{sljLambertArg}\;t\;k\;v\;\lambda)$. -/
theorem lll_bound_lt_slj_bound_of_exp_mul_sub_le {t k v lam : ℕ}
    (ht : 2 ≤ t) (htk : t ≤ k) (hv : 2 ≤ v) (hlam : 1 ≤ lam)
    (hle : Real.exp 1 * ((k.choose t : ℝ) - ((k - t).choose t : ℝ)) ≤ (k.choose t : ℝ)) :
    ((lam : ℝ) / Real.log (1 - interactionProb t v)) *
        Real.lambertWNeg (lllLambertArg t k v lam) <
      1 + ((lam : ℝ) / Real.log (1 - interactionProb t v)) *
        Real.lambertWNeg (sljLambertArg t k v lam) := by
  set p := interactionProb t v
  have h1p_pos : 0 < 1 - p := one_sub_interactionProb_pos ht hv
  have hlog_neg : Real.log (1 - p) < 0 := log_one_sub_interactionProb_neg ht hv
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam
  set M_lll := ((k.choose t : ℝ) - ((k - t).choose t : ℝ)) * (v : ℝ) ^ t *
    sljFactor t v lam * (1 - p) * Real.exp 1
  set M_slj := (k.choose t : ℝ) * (v : ℝ) ^ t * sljFactor t v lam * (1 - p)
  have hD_pos : 0 < (k.choose t : ℝ) - ((k - t).choose t : ℝ) :=
    sub_pos.mpr (by exact_mod_cast choose_sub_lt_choose (by omega) htk)
  have hM_le : M_lll ≤ M_slj := by
    calc M_lll = (Real.exp 1 * ((k.choose t : ℝ) - ((k - t).choose t : ℝ))) *
          ((v : ℝ) ^ t * sljFactor t v lam * (1 - p)) := by dsimp [M_lll]; ring
      _ ≤ (k.choose t : ℝ) * ((v : ℝ) ^ t * sljFactor t v lam * (1 - p)) :=
          mul_le_mul_of_nonneg_right hle
            (mul_nonneg (mul_nonneg (by positivity) (sljFactor_pos ht hv hlam).le) h1p_pos.le)
      _ = M_slj := by dsimp [M_slj]; ring
  have hM_lll_pos : 0 < M_lll :=
    mul_pos (mul_pos (mul_pos (mul_pos hD_pos (pow_pos (by exact_mod_cast (by omega : 0 < v)) t))
      (sljFactor_pos ht hv hlam)) h1p_pos) (Real.exp_pos 1)
  have hrpow_le : M_lll ^ (1 / (lam : ℝ)) ≤ M_slj ^ (1 / (lam : ℝ)) :=
    Real.rpow_le_rpow hM_lll_pos.le hM_le (one_div_nonneg.mpr hlam_pos.le)
  have harg_le : lllLambertArg t k v lam ≤ sljLambertArg t k v lam := by
    rw [lllLambertArg_def, sljLambertArg_def]
    change Real.log (1 - p) / (Real.exp 1 * M_lll ^ (1 / (lam : ℝ))) ≤
      Real.log (1 - p) / (Real.exp 1 * M_slj ^ (1 / (lam : ℝ)))
    have hden_lll : 0 < Real.exp 1 * M_lll ^ (1 / (lam : ℝ)) :=
      mul_pos (Real.exp_pos 1) (Real.rpow_pos_of_pos hM_lll_pos _)
    have hpos_div := div_le_div_of_nonneg_left (neg_pos.mpr hlog_neg).le hden_lll
      (mul_le_mul_of_nonneg_left hrpow_le (Real.exp_pos 1).le)
    linarith [show -Real.log (1 - p) / (Real.exp 1 * M_slj ^ (1 / (lam : ℝ))) =
        -(Real.log (1 - p) / (Real.exp 1 * M_slj ^ (1 / (lam : ℝ)))) by ring,
      show -Real.log (1 - p) / (Real.exp 1 * M_lll ^ (1 / (lam : ℝ))) =
        -(Real.log (1 - p) / (Real.exp 1 * M_lll ^ (1 / (lam : ℝ)))) by ring]
  have hW_ge := Real.lambertWNeg_antiOn
    ⟨(neg_exp_neg_one_lt_lllLambertArg ht htk hv hlam).le, lllLambertArg_lt_zero ht htk hv hlam⟩
    ⟨(neg_exp_neg_one_lt_sljLambertArg ht htk hv hlam).le, sljLambertArg_lt_zero ht htk hv hlam⟩
    harg_le
  have hmul_le := mul_le_mul_of_nonpos_left hW_ge (div_neg_of_pos_of_neg hlam_pos hlog_neg).le
  linarith

/-- For every strength $t \ge 1$, once $k \ge K$ (such as $K = t + 3 t^2$),
$e \bigl(\binom{k}{t} - \binom{k - t}{t}\bigr) < \binom{k}{t}$. -/
theorem exists_cols_threshold_exp_mul_choose_sub_lt_choose (t : ℕ) (ht : 1 ≤ t) :
    ∃ K : ℕ, ∀ k ≥ K, t ≤ k ∧
      Real.exp 1 * ((k.choose t : ℝ) - ((k - t).choose t : ℝ)) < (k.choose t : ℝ) := by
  refine ⟨t + 3 * t ^ 2, fun k hk ↦ ?_⟩
  have ht2_ge : t ≤ t ^ 2 := by nlinarith
  have htk : t ≤ k := by omega
  refine ⟨htk, ?_⟩
  have hkt_ge : 3 * t ^ 2 ≤ k - t := by omega
  have hkt_pos : (0 : ℝ) < ((k - t : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - t by nlinarith)
  set r : ℝ := (t : ℝ) / ((k - t : ℕ) : ℝ)
  have hr_nonneg : 0 ≤ r := div_nonneg (Nat.cast_nonneg t) hkt_pos.le
  have htr_le : (t : ℝ) * r ≤ 1 / 3 := by
    dsimp [r]
    rw [← mul_div_assoc, div_le_iff₀ hkt_pos]
    have hcast : 3 * (t : ℝ) ^ 2 ≤ ((k - t : ℕ) : ℝ) := by exact_mod_cast hkt_ge
    linarith [show (t : ℝ) * (t : ℝ) = (t : ℝ) ^ 2 by ring]
  have hr_le_third : r ≤ 1 / 3 := by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    nlinarith
  have hprod_le : (1 - r) ^ t * (∏ j ∈ Finset.range t, ((k - j : ℕ) : ℝ)) ≤
      ∏ j ∈ Finset.range t, ((k - t - j : ℕ) : ℝ) := by
    have hconst : (1 - r) ^ t = ∏ _j ∈ Finset.range t, (1 - r) := by simp
    rw [hconst, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (by linarith) (Nat.cast_nonneg _))
      fun j hj ↦ ?_
    have hj_lt : j < t := Finset.mem_range.mp hj
    have hsub_eq : ((k - t - j : ℕ) : ℝ) = ((k - j : ℕ) : ℝ) - (t : ℝ) := by
      have hcast : (((k - t - j + t : ℕ)) : ℝ) = ((k - j : ℕ) : ℝ) :=
        congrArg Nat.cast (show k - t - j + t = k - j by omega)
      push_cast at hcast; linarith
    have hkj_ge : ((k - t : ℕ) : ℝ) ≤ ((k - j : ℕ) : ℝ) :=
      by exact_mod_cast (show k - t ≤ k - j by omega)
    have hr_mul : (t : ℝ) ≤ r * ((k - j : ℕ) : ℝ) :=
      (div_mul_cancel₀ (t : ℝ) hkt_pos.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left hkj_ge hr_nonneg)
    rw [hsub_eq]; linarith
  have hdesc_eq (n : ℕ) : (∏ j ∈ Finset.range t, ((n - j : ℕ) : ℝ)) =
      (t.factorial : ℝ) * (n.choose t : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_prod_range n t).symm.trans
      (Nat.descFactorial_eq_factorial_mul_choose n t)
  rw [hdesc_eq k, hdesc_eq (k - t)] at hprod_le
  have hfac_pos : (0 : ℝ) < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
  have hchoose_ratio : (1 - r) ^ t * (k.choose t : ℝ) ≤ ((k - t).choose t : ℝ) := by nlinarith
  have hbern : (2 / 3 : ℝ) ≤ (1 - r) ^ t := by
    have hb := one_add_mul_le_pow (a := -r) (by linarith) t
    rw [← sub_eq_add_neg] at hb; linarith
  have hchoose_pos : (0 : ℝ) < (k.choose t : ℝ) := by exact_mod_cast Nat.choose_pos htk
  have hdiff_le : (k.choose t : ℝ) - ((k - t).choose t : ℝ) ≤ (1 / 3 : ℝ) * (k.choose t : ℝ) := by
    linarith [(mul_le_mul_of_nonneg_right hbern hchoose_pos.le).trans hchoose_ratio]
  have he_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  calc Real.exp 1 * ((k.choose t : ℝ) - ((k - t).choose t : ℝ))
      ≤ (Real.exp 1 / 3) * (k.choose t : ℝ) :=
        (mul_le_mul_of_nonneg_left hdiff_le (Real.exp_pos 1).le).trans_eq (by ring)
    _ < 1 * (k.choose t : ℝ) :=
        mul_lt_mul_of_pos_right ((div_lt_one (by norm_num)).mpr he_lt3) hchoose_pos
    _ = (k.choose t : ℝ) := one_mul _

end ClosedFormLLLBounds

/-! ### 4. Coverage Index Lower Bounds for a Fixed Number of Rows -/

section FixedNumberOfRows

private lemma add_one_lt_exp_pos {x : ℝ} (hx : 0 < x) : x + 1 < Real.exp x := by
  have hlt_sq : x + 1 < (x / 2 + 1) ^ 2 := by nlinarith [sq_pos_of_pos hx]
  have hle_exp : (x / 2 + 1) ^ 2 ≤ (Real.exp (x / 2)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp (x / 2)) 2
  exact hlt_sq.trans_le (hle_exp.trans_eq (by rw [sq, ← Real.exp_add]; ring_nf))

private lemma mul_log_exp_mul_div_lt {u₁ u₂ R : ℝ} (hu₁ : 0 < u₁) (hlt : u₁ < u₂)
    (hu₂ : u₂ ≤ R) :
    u₁ * Real.log (Real.exp 1 * R / u₁) < u₂ * Real.log (Real.exp 1 * R / u₂) := by
  have hu₂_pos : 0 < u₂ := hu₁.trans hlt
  have hR_pos : 0 < R := hu₂_pos.trans_le hu₂
  have hlog₁ : Real.log (Real.exp 1 * R / u₁) = 1 + Real.log R - Real.log u₁ := by
    rw [Real.log_div (mul_pos (Real.exp_pos 1) hR_pos).ne' hu₁.ne',
      Real.log_mul (Real.exp_pos 1).ne' hR_pos.ne', Real.log_exp]
  have hlog₂ : Real.log (Real.exp 1 * R / u₂) = 1 + Real.log R - Real.log u₂ := by
    rw [Real.log_div (mul_pos (Real.exp_pos 1) hR_pos).ne' hu₂_pos.ne',
      Real.log_mul (Real.exp_pos 1).ne' hR_pos.ne', Real.log_exp]
  have hterm₁_nonneg : 0 ≤ (u₂ - u₁) * (Real.log R - Real.log u₂) :=
    mul_nonneg (sub_nonneg.mpr hlt.le) (sub_nonneg.mpr (Real.log_le_log hu₂_pos hu₂))
  set z : ℝ := Real.log (u₂ / u₁)
  have h1 : z + 1 < u₂ / u₁ := (Real.exp_log (div_pos hu₂_pos hu₁)) ▸
    add_one_lt_exp_pos (Real.log_pos ((one_lt_div hu₁).mpr hlt))
  have h2 := mul_lt_mul_of_pos_left h1 hu₁
  dsimp [z] at h2
  rw [mul_div_cancel₀ _ hu₁.ne', Real.log_div hu₂_pos.ne' hu₁.ne'] at h2
  have hdiff : u₂ * Real.log (Real.exp 1 * R / u₂) - u₁ * Real.log (Real.exp 1 * R / u₁) =
      (u₂ - u₁) * (Real.log R - Real.log u₂) + ((u₂ - u₁) - u₁ * (Real.log u₂ - Real.log u₁)) := by
    rw [hlog₁, hlog₂]; ring
  linarith

private lemma log_div_exp_mul_mem_Ioo {N : ℕ} {b : ℝ} (hN : 1 ≤ N)
    (hb_gt : 1 / Real.exp (N : ℝ) < b) (hb_lt : b < 1) :
    Real.log b / (Real.exp 1 * (N : ℝ)) ∈ Set.Ioo (-Real.exp (-1)) 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hb_pos : 0 < b := (div_pos zero_lt_one (Real.exp_pos _)).trans hb_gt
  have hlog_gt : -(N : ℝ) < Real.log b := by
    have h1 := Real.log_lt_log (div_pos zero_lt_one (Real.exp_pos (N : ℝ))) hb_gt
    rwa [one_div, Real.log_inv, Real.log_exp] at h1
  refine ⟨?_, div_neg_of_neg_of_pos (Real.log_neg hb_pos hb_lt) (mul_pos (Real.exp_pos 1) hN_pos)⟩
  rw [lt_div_iff₀ (mul_pos (Real.exp_pos 1) hN_pos)]
  have hexp_eq : -Real.exp (-1) * (Real.exp 1 * (N : ℝ)) = -(N : ℝ) := by
    rw [← mul_assoc, neg_mul, ← Real.exp_add]; simp
  linarith

private lemma fixedRow_root_eval {N : ℕ} {b : ℝ} (hN : 1 ≤ N)
    (hb_gt : 1 / Real.exp (N : ℝ) < b) (hb_lt : b < 1) :
    let z := Real.log b / (Real.exp 1 * (N : ℝ))
    let xStar := (N : ℝ) * Real.exp (1 + Real.lambertWNeg z)
    0 < xStar ∧ xStar < (N : ℝ) ∧
      xStar * Real.log (Real.exp 1 * (N : ℝ) / xStar) = -Real.log b := by
  intro z xStar
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  obtain ⟨hz_gt, hz_lt⟩ := log_div_exp_mul_mem_Ioo hN hb_gt hb_lt
  set w := Real.lambertWNeg z
  have hw_lt : w < -1 := Real.lambertWNeg_lt_neg_one hz_gt hz_lt
  have hxStar_lt : xStar < (N : ℝ) :=
    (mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (by linarith : 1 + w < 0)) hN_pos).trans_eq
      (mul_one _)
  refine ⟨mul_pos hN_pos (Real.exp_pos _), hxStar_lt, ?_⟩
  have hquot : Real.exp 1 * (N : ℝ) / xStar = Real.exp (-w) := by
    change Real.exp 1 * (N : ℝ) / ((N : ℝ) * Real.exp (1 + w)) = Real.exp (-w)
    rw [Real.exp_add, Real.exp_neg]
    field_simp [hN_pos.ne', (Real.exp_pos 1).ne', (Real.exp_pos w).ne']
  rw [hquot, Real.log_exp]
  calc xStar * (-w) = -Real.exp 1 * (N : ℝ) * (w * Real.exp w) := by
        change ((N : ℝ) * Real.exp (1 + w)) * (-w) = _; rw [Real.exp_add]; ring
    _ = -Real.exp 1 * (N : ℝ) * z := by rw [Real.lambertWNeg_mul_exp hz_gt.le hz_lt]
    _ = -Real.log b := by dsimp [z]; field_simp [hN_pos.ne', (Real.exp_pos 1).ne']

private lemma alzahrani_exp_le_lambertWNeg {N : ℕ} {b : ℝ} (hN : 1 ≤ N)
    (hb_gt : 1 / Real.exp (N : ℝ) < b) (hb_lt : b < 1) :
    -(1 + Real.exp 1 * Real.log (-(N : ℝ) / Real.log b)) / (Real.exp 1 - 1) ≤
      1 + Real.lambertWNeg (Real.log b / (Real.exp 1 * (N : ℝ))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hb_pos : 0 < b := (div_pos zero_lt_one (Real.exp_pos _)).trans hb_gt
  have hlog_neg : Real.log b < 0 := Real.log_neg hb_pos hb_lt
  have hlog_gt : -(N : ℝ) < Real.log b := by
    have h1 := Real.log_lt_log (div_pos zero_lt_one (Real.exp_pos (N : ℝ))) hb_gt
    rwa [one_div, Real.log_inv, Real.log_exp] at h1
  set z := Real.log (-(N : ℝ) / Real.log b)
  have hquot_gt : 1 < -(N : ℝ) / Real.log b := by
    simpa [neg_div, div_neg] using (one_lt_div (neg_pos.mpr hlog_neg)).mpr (by linarith)
  have hexp_eq : -Real.exp (-z - 1) = Real.log b / (Real.exp 1 * (N : ℝ)) := by
    rw [show -z - 1 = -(z + 1) by ring, Real.exp_neg, Real.exp_add,
      Real.exp_log (zero_lt_one.trans hquot_gt)]
    field_simp [hN_pos.ne', hlog_neg.ne, (Real.exp_pos 1).ne']
  have halz := hexp_eq ▸ neg_div_exp_sub_one_mul_le_lambertWNeg (Real.log_pos hquot_gt).le
  have he_sub : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  have hlhs_eq : -(1 + Real.exp 1 * z) / (Real.exp 1 - 1) =
      1 + (-(Real.exp 1 / (Real.exp 1 - 1)) * (z + 1)) := by field_simp [he_sub.ne']; ring
  linarith

/-- Inclusive binomial partial-sum inequality $\sum_{i = 0}^m \binom{N}{i} \le (e N / m)^m$ for
$1 \le m \le N$. -/
private lemma sum_choose_range_succ_le_pow {N m : ℕ} (hm : 1 ≤ m) (hN : m ≤ N) :
    (∑ i ∈ Finset.range (m + 1), (N.choose i : ℝ)) ≤
      (Real.exp 1 * (N : ℝ) / (m : ℝ)) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (hm.trans hN)
  set x : ℝ := (m : ℝ) / (N : ℝ)
  have hx_pos : 0 < x := div_pos hm_pos hN_pos
  have hx_le_one : x ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hN)
  have hsum_mul : (∑ i ∈ Finset.range (m + 1), (N.choose i : ℝ)) * x ^ m ≤
      ∑ i ∈ Finset.range (m + 1), x ^ i * (1 : ℝ) ^ (N - i) * (N.choose i : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [one_pow, mul_one, mul_comm (x ^ i)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hx_pos.le hx_le_one (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      (Nat.cast_nonneg _)
  have hsub_full :
      (∑ i ∈ Finset.range (m + 1), x ^ i * (1 : ℝ) ^ (N - i) * (N.choose i : ℝ)) ≤
        ∑ i ∈ Finset.range (N + 1), x ^ i * (1 : ℝ) ^ (N - i) * (N.choose i : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_right hN 1)) fun _ _ _ ↦ by positivity
  have hexp_bound : (x + 1) ^ N ≤ (Real.exp 1) ^ m := by
    calc (x + 1) ^ N ≤ (Real.exp x) ^ N :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) N
      _ = Real.exp ((N : ℝ) * x) := (Real.exp_nat_mul x N).symm
      _ = Real.exp ((m : ℝ) * 1) := by congr 1; dsimp [x]; field_simp [hN_pos.ne']
      _ = (Real.exp 1) ^ m := Real.exp_nat_mul 1 m
  have hprod_le := (hsum_mul.trans hsub_full).trans ((add_pow x 1 N).symm.trans_le hexp_bound)
  rw [← le_div_iff₀ (pow_pos hx_pos m)] at hprod_le
  refine hprod_le.trans_eq ?_
  rw [← div_pow]; congr 1; dsimp [x]; field_simp [hm_pos.ne', hN_pos.ne']

private lemma binomialFailureSum_le_fixedRow_factor {N t v lam : ℕ} {B : ℝ}
    (ht : 2 ≤ t) (hv : 2 ≤ v) (hlam : 1 ≤ lam) (hlam_le_N : lam ≤ N) (hB : 0 ≤ B)
    (hsum : (∑ i ∈ Finset.range lam, (N.choose i : ℝ)) ≤ B) :
    binomialFailureSum N lam (interactionProb t v) ≤
      (1 - interactionProb t v) ^ (N + 1) *
        Real.sqrt (1 / (1 - 2 * interactionProb t v)) * B := by
  set p := interactionProb t v
  have h1p_pos : 0 < 1 - p := one_sub_interactionProb_pos ht hv
  have hcs := (binomialFailureSum_le_sljFactor_mul_sqrt ht hv hlam hlam_le_N).trans
    (mul_le_mul_of_nonneg_left ((sqrt_sum_choose_sq_le_sum_choose N lam).trans hsum)
      (mul_nonneg (pow_nonneg h1p_pos.le _) (sljFactor_pos ht hv hlam).le))
  have hprod_factor : (1 - p) ^ (N - lam + 1) * ((1 - p) ^ lam / Real.sqrt (1 - 2 * p)) =
      (1 - p) ^ (N + 1) * Real.sqrt (1 / (1 - 2 * p)) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, ← mul_div_assoc, ← pow_add,
      show (N - lam + 1) + lam = N + 1 by omega, div_eq_mul_one_div]
  refine hcs.trans ?_
  rw [← hprod_factor]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sljFactor_le_one_sub_pow_div_sqrt ht hv hlam)
      (pow_nonneg h1p_pos.le _)) hB

/-- Parameter $b = \binom{k}{t} v^t (1 - p)^{N + 1} \sqrt{1 / (1 - 2 p)}$ governing the Stein--
Lovász--Johnson coverage-index lower bound when the row count $N$ is fixed. -/
noncomputable def fixedRowParam (N t k v : ℕ) : ℝ :=
  (k.choose t : ℝ) * (v : ℝ) ^ t * (1 - interactionProb t v) ^ (N + 1) *
    Real.sqrt (1 / (1 - 2 * interactionProb t v))

/-- Definitional unfolding of `fixedRowParam`. -/
theorem fixedRowParam_def (N t k v : ℕ) :
    fixedRowParam N t k v =
      (k.choose t : ℝ) * (v : ℝ) ^ t * (1 - interactionProb t v) ^ (N + 1) *
        Real.sqrt (1 / (1 - 2 * interactionProb t v)) := by rfl

/-- Open-interval enclosure `-Real.exp (-1) < Real.log b / (Real.exp 1 * N) < 0` for the Lambert
$W_{-1}$ argument of the fixed-row bound under $1 \le N$ and $1 / e^N < b < 1$. -/
theorem fixedRows_lambertArg_mem_Ioo {N t k v : ℕ} (hN : 1 ≤ N)
    (hb_gt : 1 / Real.exp (N : ℝ) < fixedRowParam N t k v)
    (hb_lt : fixedRowParam N t k v < 1) :
    Real.log (fixedRowParam N t k v) / (Real.exp 1 * (N : ℝ)) ∈
      Set.Ioo (-Real.exp (-1)) 0 :=
  log_div_exp_mul_mem_Ioo hN hb_gt hb_lt

/-- Whenever $1 / e^N < b < 1 / (e N)$, the coverage index
$\lambda = \lceil N \exp(1 + W_{-1}(\log b / (e N))) \rceil - 1$ is at least $1$. -/
theorem one_le_fixedRows_lambda_of_lt {N t k v : ℕ} (hN : 1 ≤ N)
    (hb_gt : 1 / Real.exp (N : ℝ) < fixedRowParam N t k v)
    (hb_lt : fixedRowParam N t k v < 1 / (Real.exp 1 * (N : ℝ))) :
    1 ≤ Nat.ceil ((N : ℝ) * Real.exp (1 + Real.lambertWNeg
      (Real.log (fixedRowParam N t k v) / (Real.exp 1 * (N : ℝ))))) - 1 := by
  set b := fixedRowParam N t k v
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have he_gt_one : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hb_lt_one : b < 1 := hb_lt.trans ((div_lt_one (by positivity)).mpr (by nlinarith))
  have hb_pos : 0 < b := (div_pos zero_lt_one (Real.exp_pos _)).trans hb_gt
  obtain ⟨hxStar_pos, _, hxStar_eq⟩ := fixedRow_root_eval hN hb_gt hb_lt_one
  set xStar := (N : ℝ) * Real.exp (1 + Real.lambertWNeg (Real.log b / (Real.exp 1 * (N : ℝ))))
  have h1_lt_xStar : 1 < xStar := by
    by_contra hle
    push Not at hle
    have hf_le : xStar * Real.log (Real.exp 1 * (N : ℝ) / xStar) ≤
        1 * Real.log (Real.exp 1 * (N : ℝ) / 1) := by
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq]
      · exact (mul_log_exp_mul_div_lt hxStar_pos hlt hN_ge_one).le
    have hlog_b : Real.log b < -Real.log (Real.exp 1 * (N : ℝ)) := by
      have h1 := Real.log_lt_log hb_pos hb_lt
      rwa [one_div, Real.log_inv] at h1
    rw [hxStar_eq, div_one, one_mul] at hf_le
    linarith
  have hceil_gt : 1 < Nat.ceil xStar := Nat.lt_ceil.mpr (by exact_mod_cast h1_lt_xStar)
  omega

/-- **Fixed-row covering array existence via $W_{-1}$**: for $1 \le N$, $2 \le t \le k$, $2 \le v$,
and $1 / e^N < b < 1$ where $b = \mathrm{fixedRowParam}\;N\;t\;k\;v$, there exists an $N \times k$
covering array of strength $t$ and coverage index
$\lambda = \lceil N \exp(1 + W_{-1}(\log b / (e N))) \rceil - 1$. -/
theorem exists_isCoveringArray_fixedRows_lambertWNeg {N t k v : ℕ}
    (hN : 1 ≤ N) (ht : 2 ≤ t) (htk : t ≤ k) (hv : 2 ≤ v)
    (hb_gt : 1 / Real.exp (N : ℝ) < fixedRowParam N t k v)
    (hb_lt : fixedRowParam N t k v < 1) :
    ∃ A : Fin N → Fin k → Fin v,
      IsCoveringArray
        (Nat.ceil ((N : ℝ) * Real.exp (1 + Real.lambertWNeg
          (Real.log (fixedRowParam N t k v) / (Real.exp 1 * (N : ℝ))))) - 1) t A := by
  set b := fixedRowParam N t k v
  set xStar := (N : ℝ) * Real.exp (1 + Real.lambertWNeg (Real.log b / (Real.exp 1 * (N : ℝ))))
  set lam : ℕ := Nat.ceil xStar - 1
  rcases Nat.eq_zero_or_pos lam with hlam0 | hlam_pos
  · refine ⟨fun _ _ ↦ ⟨0, by omega⟩, ?_⟩
    rw [hlam0, isCoveringArray_iff]
    exact fun _ _ _ ↦ Nat.zero_le _
  · have hlam : 1 ≤ lam := hlam_pos
    have hb_pos : 0 < b := (div_pos zero_lt_one (Real.exp_pos _)).trans hb_gt
    obtain ⟨hxStar_pos, hxStar_lt, hxStar_eq⟩ := fixedRow_root_eval hN hb_gt hb_lt
    have hceil_pos : 1 ≤ Nat.ceil xStar := Nat.ceil_pos.mpr hxStar_pos
    have hlam_lt_xStar : (lam : ℝ) < xStar := by
      have hceil_lt : (Nat.ceil xStar : ℝ) < xStar + 1 := Nat.ceil_lt_add_one hxStar_pos.le
      have hcast : (lam : ℝ) = (Nat.ceil xStar : ℝ) - 1 := by
        simpa [lam] using (Nat.cast_sub (R := ℝ) hceil_pos)
      linarith
    have hlam_le_N : lam ≤ N := (Nat.cast_lt.mp (hlam_lt_xStar.trans hxStar_lt)).le
    have hlam_real_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hf_lt :=
      (mul_log_exp_mul_div_lt hlam_real_pos hlam_lt_xStar hxStar_lt.le).trans_eq hxStar_eq
    have hquot_pos : 0 < Real.exp 1 * (N : ℝ) / (lam : ℝ) :=
      div_pos (mul_pos (Real.exp_pos 1) hN_pos) hlam_real_pos
    have hpow_lt_inv : (Real.exp 1 * (N : ℝ) / (lam : ℝ)) ^ lam < b⁻¹ := by
      have hexp := Real.exp_lt_exp.mpr hf_lt
      rwa [Real.exp_nat_mul, Real.exp_log hquot_pos, Real.exp_neg, Real.exp_log hb_pos] at hexp
    have hb_pow_lt : b * (Real.exp 1 * (N : ℝ) / (lam : ℝ)) ^ lam < 1 :=
      (mul_lt_mul_of_pos_left hpow_lt_inv hb_pos).trans_eq (mul_inv_cancel₀ hb_pos.ne')
    have hstep := binomialFailureSum_le_fixedRow_factor ht hv hlam hlam_le_N (by positivity)
      (sum_choose_le_pow_div hlam hlam_le_N)
    have hbsum_lt : (k.choose t : ℝ) * (v : ℝ) ^ t *
        binomialFailureSum N lam (interactionProb t v) < 1 :=
      ((mul_le_mul_of_nonneg_left hstep (by positivity)).trans_eq
        (by dsimp [b]; rw [fixedRowParam_def]; ring)).trans_lt hb_pow_lt
    rw [binomialFailureSum_def, interactionProb_def] at hbsum_lt
    exact exists_isCoveringArray_of_binomialSum_lt_one htk (by omega) hbsum_lt

/-- **$W_{-1}$-free fixed-row covering array existence**: for $1 \le N$, $2 \le t \le k$,
$2 \le v$, and $1 / e^N < b < 1$, every integer
$\lambda \le \lceil N \exp(-(1 + e \log(-N / \log b)) / (e - 1)) \rceil - 1$ admits a covering
array $\mathsf{CA}_\lambda(N; t, k, v)$. -/
theorem exists_isCoveringArray_fixedRows_exp_log {N t k v lam : ℕ}
    (hN : 1 ≤ N) (ht : 2 ≤ t) (htk : t ≤ k) (hv : 2 ≤ v)
    (hb_gt : 1 / Real.exp (N : ℝ) < fixedRowParam N t k v)
    (hb_lt : fixedRowParam N t k v < 1)
    (hlam : lam ≤ Nat.ceil ((N : ℝ) * Real.exp
      (-(1 + Real.exp 1 * Real.log (-(N : ℝ) / Real.log (fixedRowParam N t k v))) /
        (Real.exp 1 - 1))) - 1) :
    ∃ A : Fin N → Fin k → Fin v, IsCoveringArray lam t A := by
  have hmul_le := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (alzahrani_exp_le_lambertWNeg hN hb_gt hb_lt)) (Nat.cast_nonneg N)
  have hlam_le := hlam.trans (Nat.sub_le_sub_right (Nat.ceil_mono hmul_le) 1)
  obtain ⟨A, hA⟩ := exists_isCoveringArray_fixedRows_lambertWNeg hN ht htk hv hb_gt hb_lt
  exact ⟨A, isCoveringArray_iff.mpr fun S hS x ↦
    hlam_le.trans (isCoveringArray_iff.mp hA S hS x)⟩

/-- Parameter $b' = e \bigl(\binom{k}{t} - \binom{k - t}{t}\bigr) v^t (1 - p)^{N + 1}
\sqrt{1 / (1 - 2 p)}$ governing the Lovász local lemma fixed-row coverage-index lower bound. -/
noncomputable def fixedRowLLLParam (N t k v : ℕ) : ℝ :=
  Real.exp 1 * ((k.choose t : ℝ) - ((k - t).choose t : ℝ)) * (v : ℝ) ^ t *
    (1 - interactionProb t v) ^ (N + 1) * Real.sqrt (1 / (1 - 2 * interactionProb t v))

/-- Definitional unfolding of `fixedRowLLLParam`. -/
theorem fixedRowLLLParam_def (N t k v : ℕ) :
    fixedRowLLLParam N t k v =
      Real.exp 1 * ((k.choose t : ℝ) - ((k - t).choose t : ℝ)) * (v : ℝ) ^ t *
        (1 - interactionProb t v) ^ (N + 1) *
          Real.sqrt (1 / (1 - 2 * interactionProb t v)) := by rfl

/-- Open-interval enclosure `-Real.exp (-1) < Real.log b' / (Real.exp 1 * N) < 0` for the Lambert
$W_{-1}$ argument of the Local Lemma fixed-row bound under $1 \le N$ and $1 / e^N < b' < 1$. -/
theorem fixedRows_lll_lambertArg_mem_Ioo {N t k v : ℕ} (hN : 1 ≤ N)
    (hb_gt : 1 / Real.exp (N : ℝ) < fixedRowLLLParam N t k v)
    (hb_lt : fixedRowLLLParam N t k v < 1) :
    Real.log (fixedRowLLLParam N t k v) / (Real.exp 1 * (N : ℝ)) ∈
      Set.Ioo (-Real.exp (-1)) 0 :=
  log_div_exp_mul_mem_Ioo hN hb_gt hb_lt

/-- Under $1 \le N$ and $1 / e^N < b' < 1$, the Local Lemma fixed-row redundancy ceiling
$\lceil N \exp(1 + W_{-1}(\log b' / (e N))) \rceil$ is always at least $1$. -/
theorem one_le_fixedRows_lll_lambda {N t k v : ℕ} (hN : 1 ≤ N)
    (hb_gt : 1 / Real.exp (N : ℝ) < fixedRowLLLParam N t k v)
    (hb_lt : fixedRowLLLParam N t k v < 1) :
    1 ≤ Nat.ceil ((N : ℝ) * Real.exp (1 + Real.lambertWNeg
      (Real.log (fixedRowLLLParam N t k v) / (Real.exp 1 * (N : ℝ))))) :=
  Nat.ceil_pos.mpr (fixedRow_root_eval hN hb_gt hb_lt).1

/-- **Lovász local lemma fixed-row covering array existence via $W_{-1}$**: for $1 \le N$,
$2 \le t \le k$, $2 \le v$, and $1 / e^N < b' < 1$ with
$b' = \mathrm{fixedRowLLLParam}\;N\;t\;k\;v$, there exists a covering array
$\mathsf{CA}_\lambda(N; t, k, v)$ of index
$\lambda = \lceil N \exp(1 + W_{-1}(\log b' / (e N))) \rceil$ (without subtracting $1$). -/
theorem exists_isCoveringArray_fixedRows_lll_lambertWNeg {N t k v : ℕ}
    (hN : 1 ≤ N) (ht : 2 ≤ t) (htk : t ≤ k) (hv : 2 ≤ v)
    (hb_gt : 1 / Real.exp (N : ℝ) < fixedRowLLLParam N t k v)
    (hb_lt : fixedRowLLLParam N t k v < 1) :
    ∃ A : Fin N → Fin k → Fin v,
      IsCoveringArray
        (Nat.ceil ((N : ℝ) * Real.exp (1 + Real.lambertWNeg
          (Real.log (fixedRowLLLParam N t k v) / (Real.exp 1 * (N : ℝ)))))) t A := by
  set b' := fixedRowLLLParam N t k v
  set xStar := (N : ℝ) * Real.exp (1 + Real.lambertWNeg (Real.log b' / (Real.exp 1 * (N : ℝ))))
  set lam : ℕ := Nat.ceil xStar
  obtain ⟨hxStar_pos, hxStar_lt, hxStar_eq⟩ := fixedRow_root_eval hN hb_gt hb_lt
  have hlam : 1 ≤ lam := Nat.ceil_pos.mpr hxStar_pos
  have hlam_le_N : lam ≤ N := Nat.ceil_le.mpr hxStar_lt.le
  set p := interactionProb t v
  have hp_pos : 0 < p := interactionProb_pos (by omega)
  have h1p_pos : 0 < 1 - p := one_sub_interactionProb_pos ht hv
  have h12p_pos : 0 < 1 - 2 * p := one_sub_two_mul_interactionProb_pos ht hv
  have hD_pos : 0 < (k.choose t : ℝ) - ((k - t).choose t : ℝ) :=
    sub_pos.mpr (by exact_mod_cast choose_sub_lt_choose (by omega) htk)
  rcases eq_or_lt_of_le hlam with hlam1 | hlam_gt
  · rw [← hlam1]
    refine exists_isCoveringArray_of_lll_binomialSum_le_one (by omega) htk (by omega) ?_
    rw [binomialFailureSum_one]
    have hfac_ge_one : 1 ≤ (1 - p) * Real.sqrt (1 / (1 - 2 * p)) := by
      have hsq_ge : 1 ≤ ((1 - p) * Real.sqrt (1 / (1 - 2 * p))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_pos zero_lt_one h12p_pos).le, mul_one_div,
          one_le_div h12p_pos]
        nlinarith [sq_pos_of_pos hp_pos]
      nlinarith [show 0 ≤ (1 - p) * Real.sqrt (1 / (1 - 2 * p)) by positivity]
    have hle_b' : Real.exp 1 * ((k.choose t : ℝ) - ((k - t).choose t : ℝ)) * (v : ℝ) ^ t *
        (1 - p) ^ N ≤ b' := by
      calc Real.exp 1 * ((k.choose t : ℝ) - ((k - t).choose t : ℝ)) * (v : ℝ) ^ t * (1 - p) ^ N
          ≤ (Real.exp 1 * ((k.choose t : ℝ) - ((k - t).choose t : ℝ)) * (v : ℝ) ^ t *
              (1 - p) ^ N) * ((1 - p) * Real.sqrt (1 / (1 - 2 * p))) :=
            (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left hfac_ge_one (by positivity))
        _ = b' := by dsimp [b']; rw [fixedRowLLLParam_def, pow_succ]; ring
    exact hle_b'.trans hb_lt.le
  · obtain ⟨m, hm_eq⟩ : ∃ m, lam = m + 1 := ⟨lam - 1, by omega⟩
    have hm : 1 ≤ m := by omega
    have hm_le_N : m ≤ N := by omega
    have hm_real_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hm_lt_xStar : (m : ℝ) < xStar := by
      have hceil_lt : (lam : ℝ) < xStar + 1 := Nat.ceil_lt_add_one hxStar_pos.le
      have hcast : (lam : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hm_eq
      linarith
    have hb'_pos : 0 < b' := (div_pos zero_lt_one (Real.exp_pos _)).trans hb_gt
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hf_lt := (mul_log_exp_mul_div_lt hm_real_pos hm_lt_xStar hxStar_lt.le).trans_eq hxStar_eq
    have hquot_pos : 0 < Real.exp 1 * (N : ℝ) / (m : ℝ) :=
      div_pos (mul_pos (Real.exp_pos 1) hN_pos) hm_real_pos
    have hpow_lt_inv : (Real.exp 1 * (N : ℝ) / (m : ℝ)) ^ m < b'⁻¹ := by
      have hexp := Real.exp_lt_exp.mpr hf_lt
      rwa [Real.exp_nat_mul, Real.exp_log hquot_pos, Real.exp_neg, Real.exp_log hb'_pos] at hexp
    have hb'_pow_lt : b' * (Real.exp 1 * (N : ℝ) / (m : ℝ)) ^ m < 1 :=
      (mul_lt_mul_of_pos_left hpow_lt_inv hb'_pos).trans_eq (mul_inv_cancel₀ hb'_pos.ne')
    have hstep := binomialFailureSum_le_fixedRow_factor ht hv hlam hlam_le_N (by positivity)
      (hm_eq ▸ sum_choose_range_succ_le_pow hm hm_le_N)
    refine exists_isCoveringArray_of_lll_binomialSum_le_one (by omega) htk (by omega) ?_
    exact ((mul_le_mul_of_nonneg_left hstep (by positivity)).trans_eq
      (by dsimp [b']; rw [fixedRowLLLParam_def]; ring)).trans hb'_pow_lt.le

/-- Positivity `1 ≤ Nat.ceil ...` for the $W_{-1}$-free Local Lemma fixed-row coverage-index
bound when $1 \le N$. -/
theorem one_le_fixedRows_lll_exp_log_bound {N t k v : ℕ} (hN : 1 ≤ N) :
    1 ≤ Nat.ceil ((N : ℝ) * Real.exp
      (-(1 + Real.exp 1 * Real.log (-(N : ℝ) / Real.log (fixedRowLLLParam N t k v))) /
        (Real.exp 1 - 1))) :=
  Nat.ceil_pos.mpr (mul_pos (by exact_mod_cast hN) (Real.exp_pos _))

/-- **$W_{-1}$-free Lovász local lemma fixed-row covering array existence**: for $1 \le N$,
$2 \le t \le k$, $2 \le v$, and $1 / e^N < b' < 1$, every integer
$\lambda \le \lceil N \exp(-(1 + e \log(-N / \log b')) / (e - 1)) \rceil$ (without subtracting $1$)
admits a covering array $\mathsf{CA}_\lambda(N; t, k, v)$. -/
theorem exists_isCoveringArray_fixedRows_lll_exp_log {N t k v lam : ℕ}
    (hN : 1 ≤ N) (ht : 2 ≤ t) (htk : t ≤ k) (hv : 2 ≤ v)
    (hb_gt : 1 / Real.exp (N : ℝ) < fixedRowLLLParam N t k v)
    (hb_lt : fixedRowLLLParam N t k v < 1)
    (hlam : lam ≤ Nat.ceil ((N : ℝ) * Real.exp
      (-(1 + Real.exp 1 * Real.log (-(N : ℝ) / Real.log (fixedRowLLLParam N t k v))) /
        (Real.exp 1 - 1)))) :
    ∃ A : Fin N → Fin k → Fin v, IsCoveringArray lam t A := by
  have hmul_le := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (alzahrani_exp_le_lambertWNeg hN hb_gt hb_lt)) (Nat.cast_nonneg N)
  have hlam_le := hlam.trans (Nat.ceil_mono hmul_le)
  obtain ⟨A, hA⟩ := exists_isCoveringArray_fixedRows_lll_lambertWNeg hN ht htk hv hb_gt hb_lt
  exact ⟨A, isCoveringArray_iff.mpr fun S hS x ↦
    hlam_le.trans (isCoveringArray_iff.mp hA S hS x)⟩

/-- At alphabet size $v = 1$, $p = 1$ gives $1 - 2p = -1 < 0$ (so $\sqrt{1 / (1 - 2p)} =
\sqrt{-1}$ is undefined on $\mathbb{R}$) and makes `fixedRowParam N t k 1` and
`fixedRowLLLParam N t k 1` vanish identically, so $1 / e^N < b$ is unsatisfiable at $v = 1$. -/
theorem fixedRowParam_at_alphabet_one (N t k : ℕ) :
    1 - 2 * interactionProb t 1 = -1 ∧
      fixedRowParam N t k 1 = 0 ∧
      fixedRowLLLParam N t k 1 = 0 ∧
      ¬ (1 / Real.exp (N : ℝ) < fixedRowParam N t k 1) ∧
      ¬ (1 / Real.exp (N : ℝ) < fixedRowLLLParam N t k 1) := by
  have hp : interactionProb t 1 = 1 := by simp [interactionProb_def]
  have h1 : fixedRowParam N t k 1 = 0 := by simp [fixedRowParam_def, hp]
  have h2 : fixedRowLLLParam N t k 1 = 0 := by simp [fixedRowLLLParam_def, hp]
  have hpos : 0 < 1 / Real.exp (N : ℝ) := div_pos zero_lt_one (Real.exp_pos _)
  exact ⟨by linarith, h1, h2, h1 ▸ not_lt_of_gt hpos, h2 ▸ not_lt_of_gt hpos⟩

private lemma sqrt_two_bounds :
    (1 : ℝ) < Real.sqrt (1 / (1 - 2 * (1 / (2 : ℝ) ^ 2))) ∧
      Real.sqrt (1 / (1 - 2 * (1 / (2 : ℝ) ^ 2))) < 3 / 2 := by
  have hrad : (1 / (1 - 2 * (1 / (2 : ℝ) ^ 2))) = 2 := by norm_num
  rw [hrad]
  exact ⟨Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num),
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2 : ℝ) < (3 / 2 : ℝ) ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num))⟩

/-- Concrete non-vacuity witness on $(N, t, k, v) = (20, 2, 2, 2)$ confirming joint satisfiability
of $1 / e^N < \mathrm{fixedRowParam}\;N\;t\;k\;v < 1 / (e N) < 1$. -/
theorem fixedRowParam_twenty_two_two_two_bounds :
    1 / Real.exp (20 : ℝ) < fixedRowParam 20 2 2 2 ∧
      fixedRowParam 20 2 2 2 < 1 / (Real.exp 1 * (20 : ℝ)) := by
  obtain ⟨hsqrt_gt, hsqrt_lt⟩ := sqrt_two_bounds
  rw [fixedRowParam_def, interactionProb_def]
  push_cast
  rw [show ((2 : ℕ).choose 2 : ℝ) = 1 by norm_num,
    show (1 - 1 / (2 : ℝ) ^ 2) = 3 / 4 by norm_num]
  constructor
  · have he_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hinv_lt : 1 / Real.exp 1 < 3 / 4 :=
      (div_lt_div_iff₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith)
    have hpow_lt : 1 / Real.exp (20 : ℝ) < (3 / 4 : ℝ) ^ 20 := by
      have h := pow_lt_pow_left₀ hinv_lt (by positivity) (n := 20) (by omega)
      rwa [one_div_pow, ← Real.exp_nat_mul, show ((20 : ℕ) : ℝ) * 1 = 20 by norm_num] at h
    calc 1 / Real.exp (20 : ℝ) < (3 / 4 : ℝ) ^ 20 := hpow_lt
      _ ≤ 1 * (2 : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (20 + 1) * 1 := by norm_num
      _ < 1 * (2 : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (20 + 1) *
            Real.sqrt (1 / (1 - 2 * (1 / (2 : ℝ) ^ 2))) :=
          mul_lt_mul_of_pos_left hsqrt_gt (by positivity)
  · have he_lt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    calc 1 * (2 : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (20 + 1) *
            Real.sqrt (1 / (1 - 2 * (1 / (2 : ℝ) ^ 2)))
        < 1 * (2 : ℝ) ^ 2 * (3 / 4 : ℝ) ^ 21 * (3 / 2 : ℝ) :=
          mul_lt_mul_of_pos_left hsqrt_lt (by positivity)
      _ < 1 / (2.72 * 20) := by norm_num
      _ < 1 / (Real.exp 1 * 20) := one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- Concrete non-vacuity witness on $(N, t, k, v) = (10, 2, 2, 2)$ confirming joint satisfiability
of $1 / e^N < \mathrm{fixedRowLLLParam}\;N\;t\;k\;v < 1$. -/
theorem fixedRowLLLParam_ten_two_two_two_bounds :
    1 / Real.exp (10 : ℝ) < fixedRowLLLParam 10 2 2 2 ∧
      fixedRowLLLParam 10 2 2 2 < 1 := by
  obtain ⟨hsqrt_gt, hsqrt_lt⟩ := sqrt_two_bounds
  rw [fixedRowLLLParam_def, interactionProb_def]
  push_cast
  rw [show ((2 : ℕ).choose 2 : ℝ) - (((2 - 2 : ℕ).choose 2) : ℝ) = 1 by norm_num,
    show (1 - 1 / (2 : ℝ) ^ 2) = 3 / 4 by norm_num]
  constructor
  · have he_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hinv_lt : 1 / Real.exp 1 < 3 / 4 :=
      (div_lt_div_iff₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith)
    have hpow_lt : 1 / Real.exp (10 : ℝ) < (3 / 4 : ℝ) ^ 10 := by
      have h := pow_lt_pow_left₀ hinv_lt (by positivity) (n := 10) (by omega)
      rwa [one_div_pow, ← Real.exp_nat_mul, show ((10 : ℕ) : ℝ) * 1 = 10 by norm_num] at h
    calc 1 / Real.exp (10 : ℝ) < (3 / 4 : ℝ) ^ 10 := hpow_lt
      _ ≤ 2 * 1 * (2 : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (10 + 1) * 1 := by norm_num
      _ ≤ Real.exp 1 * 1 * (2 : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (10 + 1) * 1 := by linarith
      _ < Real.exp 1 * 1 * (2 : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (10 + 1) *
            Real.sqrt (1 / (1 - 2 * (1 / (2 : ℝ) ^ 2))) :=
          mul_lt_mul_of_pos_left hsqrt_gt (by positivity)
  · have he_lt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have h1 : Real.exp 1 * 1 * (2 : ℝ) ^ 2 * (3 / 4 : ℝ) ^ 11 <
        2.72 * 1 * (2 : ℝ) ^ 2 * (3 / 4 : ℝ) ^ 11 := by linarith
    exact (mul_lt_mul'' h1 hsqrt_lt (by positivity) (by positivity)).trans (by norm_num)

/-- Concrete non-vacuity witness on $(N, t, k, v) = (60, 2, 2, 2)$ confirming joint satisfiability
of $1 / e^N < b < 1$ together with a strictly positive integer upper bound
$1 \le \lceil N \exp(-(1 + e \log(-N / \log b)) / (e - 1)) \rceil - 1$ in
`exists_isCoveringArray_fixedRows_exp_log`. -/
theorem fixedRowParam_sixty_two_two_two_exp_log_pos :
    1 / Real.exp (60 : ℝ) < fixedRowParam 60 2 2 2 ∧
      fixedRowParam 60 2 2 2 < 1 ∧
      1 ≤ Nat.ceil ((60 : ℝ) * Real.exp
        (-(1 + Real.exp 1 * Real.log (-(60 : ℝ) / Real.log (fixedRowParam 60 2 2 2))) /
          (Real.exp 1 - 1))) - 1 := by
  obtain ⟨hsqrt_gt, hsqrt_lt⟩ := sqrt_two_bounds
  have he_gt : 2.71 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_lt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have he_sub : 0 < Real.exp 1 - 1 := by linarith
  have hb_eq : fixedRowParam 60 2 2 2 =
      1 * (2 : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (60 + 1) *
        Real.sqrt (1 / (1 - 2 * (1 / (2 : ℝ) ^ 2))) := by
    rw [fixedRowParam_def, interactionProb_def]; push_cast
    rw [show ((2 : ℕ).choose 2 : ℝ) = 1 by norm_num,
      show (1 - 1 / (2 : ℝ) ^ 2) = 3 / 4 by norm_num]
  have hb_gt : 1 / Real.exp (60 : ℝ) < fixedRowParam 60 2 2 2 := by
    rw [hb_eq]
    have hinv_lt : 1 / Real.exp 1 < 3 / 4 :=
      (div_lt_div_iff₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith)
    have hpow_lt : 1 / Real.exp (60 : ℝ) < (3 / 4 : ℝ) ^ 60 := by
      have h := pow_lt_pow_left₀ hinv_lt (by positivity) (n := 60) (by omega)
      rwa [one_div_pow, ← Real.exp_nat_mul, show ((60 : ℕ) : ℝ) * 1 = 60 by norm_num] at h
    calc 1 / Real.exp (60 : ℝ) < (3 / 4 : ℝ) ^ 60 := hpow_lt
      _ ≤ 1 * (2 : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (60 + 1) * 1 := by norm_num
      _ < 1 * (2 : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (60 + 1) *
            Real.sqrt (1 / (1 - 2 * (1 / (2 : ℝ) ^ 2))) :=
          mul_lt_mul_of_pos_left hsqrt_gt (by positivity)
  have hb_pos : 0 < fixedRowParam 60 2 2 2 := (div_pos zero_lt_one (Real.exp_pos _)).trans hb_gt
  have hb_lt_exp : fixedRowParam 60 2 2 2 < Real.exp (-13) := by
    have h4 : (3 / 4 : ℝ) ^ 4 < Real.exp (-1) := by
      rw [show (3 / 4 : ℝ) ^ 4 = 81 / 256 by norm_num, Real.exp_neg, inv_eq_one_div,
        div_lt_div_iff₀ (by norm_num) (Real.exp_pos 1)]
      linarith
    have h60 : (3 / 4 : ℝ) ^ 60 < Real.exp (-15) := by
      have hpow := pow_lt_pow_left₀ h4 (by norm_num) (n := 15) (by omega)
      rwa [← pow_mul, ← Real.exp_nat_mul, show ((15 : ℕ) : ℝ) * -1 = -15 by norm_num] at hpow
    have h92 : (9 / 2 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    calc fixedRowParam 60 2 2 2
        < 1 * (2 : ℝ) ^ 2 * (3 / 4 : ℝ) ^ 61 * (3 / 2 : ℝ) := by
          rw [hb_eq]; exact mul_lt_mul_of_pos_left hsqrt_lt (by positivity)
      _ = (9 / 2 : ℝ) * (3 / 4 : ℝ) ^ 60 := by ring
      _ < Real.exp 2 * Real.exp (-15) :=
          mul_lt_mul'' h92 h60 (by norm_num) (by positivity)
      _ = Real.exp (-13) := by rw [← Real.exp_add]; norm_num
  have hb_lt_one : fixedRowParam 60 2 2 2 < 1 :=
    hb_lt_exp.trans (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨hb_gt, hb_lt_one, ?_⟩
  have hlog_b_lt : Real.log (fixedRowParam 60 2 2 2) < -13 := by
    simpa using Real.log_lt_log hb_pos hb_lt_exp
  have hneg_log_gt : 13 < -Real.log (fixedRowParam 60 2 2 2) := by linarith
  have hquot_pos : 0 < -(60 : ℝ) / Real.log (fixedRowParam 60 2 2 2) := by
    rw [show -(60 : ℝ) / Real.log (fixedRowParam 60 2 2 2) =
      (60 : ℝ) / (-Real.log (fixedRowParam 60 2 2 2)) by ring]
    positivity
  have hquot_lt : -(60 : ℝ) / Real.log (fixedRowParam 60 2 2 2) < Real.exp 2 := by
    have hdiv5 : (60 : ℝ) / (-Real.log (fixedRowParam 60 2 2 2)) < 5 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    have h5_exp2 : (5 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    calc -(60 : ℝ) / Real.log (fixedRowParam 60 2 2 2)
        = (60 : ℝ) / (-Real.log (fixedRowParam 60 2 2 2)) := by ring
      _ < 5 := hdiv5
      _ < Real.exp 2 := h5_exp2
  have hlog_quot_lt : Real.log (-(60 : ℝ) / Real.log (fixedRowParam 60 2 2 2)) < 2 := by
    simpa using Real.log_lt_log hquot_pos hquot_lt
  have hexp_arg_gt : -4 <
      -(1 + Real.exp 1 * Real.log (-(60 : ℝ) / Real.log (fixedRowParam 60 2 2 2))) /
        (Real.exp 1 - 1) := by
    rw [lt_div_iff₀ he_sub]
    nlinarith [mul_lt_mul_of_pos_left hlog_quot_lt (Real.exp_pos 1)]
  have hexp4_lt : Real.exp 4 < 60 := by
    have h := pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (n := 4) (by omega)
    rw [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * 1 = 4 by norm_num] at h
    exact h.trans (by norm_num)
  have hprod_gt_one : 1 < (60 : ℝ) * Real.exp
      (-(1 + Real.exp 1 * Real.log (-(60 : ℝ) / Real.log (fixedRowParam 60 2 2 2))) /
        (Real.exp 1 - 1)) := by
    have h1 : 1 < (60 : ℝ) * Real.exp (-4) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, one_lt_div (Real.exp_pos 4)]
      exact hexp4_lt
    exact h1.trans (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hexp_arg_gt) (by norm_num))
  have hceil_gt : 1 < Nat.ceil ((60 : ℝ) * Real.exp
      (-(1 + Real.exp 1 * Real.log (-(60 : ℝ) / Real.log (fixedRowParam 60 2 2 2))) /
        (Real.exp 1 - 1))) := Nat.lt_ceil.mpr (by exact_mod_cast hprod_gt_one)
  omega

end FixedNumberOfRows

end Papers.arxiv_2211_01209
