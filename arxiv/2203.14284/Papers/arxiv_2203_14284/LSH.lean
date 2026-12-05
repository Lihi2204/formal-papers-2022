module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allon Adir, Ehud Aharoni, Nir Drucker, Eyal
   Kushnir, Ramy Masalha, Michael Mirkin, Omri Soceanu, "Privacy-preserving record linkage using
   local sensitive hash and private set intersection", arXiv:2203.14284,
   https://arxiv.org/abs/2203.14284, DOI: https://doi.org/10.1007/978-3-031-16815-4_22. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.LocalitySensitiveHash
public import CslibFrontier.Probability.LocalitySensitiveHash.MinHash
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entity Resolution, Shingles, Jaccard Index, Min-Hash, Banded LSH, and Algorithms

Formalizes Sections 2.1–2.2 (`sec:ER`, `sec:LSH`), Appendix C (`sec:jaccard`), and Appendix E
(`alg:lsh-REC`, `alg:get-shingles`, `alg:lsh-FG`) of Adir et al., *Privacy-preserving record
linkage using local sensitive hash and private set intersection* (`arXiv:2203.14284`,
`main.tex:316-424,751-805,846-929`).

## Main definitions

* `Papers.arxiv_2203_14284.similarityIndicator`: similarity threshold indicator
  $I^\mu_t : \mathcal{R} \times \mathcal{R} \to \{0, 1\}$.
* `Papers.arxiv_2203_14284.erBipartiteGraph`: the entity-resolution bipartite graph
  $G = (U, V, E)$ on datasets $D_s, D_r$.
* `Papers.arxiv_2203_14284.shingleList`, `Papers.arxiv_2203_14284.shingles`: $k$-shingles
  (contiguous length-$k$ sublists/substrings).
* `Papers.arxiv_2203_14284.jaccardIndex`: Jaccard similarity coefficient
  (`Cslib.Probability.jaccard`).
* `Papers.arxiv_2203_14284.minHash`, `Papers.arxiv_2203_14284.minHashOfHash`: Min-Hash under a
  ranking permutation (`Cslib.Probability.minHash`) or an arbitrary ordered-codomain hash function.
* `Papers.arxiv_2203_14284.lshBand`, `Papers.arxiv_2203_14284.lshSignature`,
  `Papers.arxiv_2203_14284.lshMatch`: banded Min-Hash LSH and band-collision indicator.
* `Papers.arxiv_2203_14284.jaccardConfidenceInterval`: the $95\%$ Wald-style binomial confidence
  interval for $J$ from $h$ matching bands out of $B$ (Eq. `eq:95conf2`).
* `Papers.arxiv_2203_14284.buildFieldGroup`, `Papers.arxiv_2203_14284.getWeightedShingles`,
  `Papers.arxiv_2203_14284.calcH`, `Papers.arxiv_2203_14284.lshFG`: Algorithms 1–3 from
  Appendix E (`alg:lsh-REC`, `alg:get-shingles`, `alg:lsh-FG`).

## Main results

* `Papers.arxiv_2203_14284.erBipartiteGraph_isBipartite`: the ER graph is bipartite.
* `Papers.arxiv_2203_14284.jaccardIndex_eq_div` (Eq. `eq:Jaccard`) and
  `Papers.arxiv_2203_14284.jaccardIndex_eq_inter_div_add_sub` (Appendix C.2.2).
* `Papers.arxiv_2203_14284.example1_shingles5_card`,
  `Papers.arxiv_2203_14284.example1_jaccard5`,
  `Papers.arxiv_2203_14284.example1_jaccard11`: verification of Example 1 (`main.tex:350-367`).
* `Papers.arxiv_2203_14284.observation_minHash_jaccard` (Observation 1, `obs:mihashjac`).
* `Papers.arxiv_2203_14284.observation_lshMatch_prob` (Observation 2, `eq:P_J`).
* `Papers.arxiv_2203_14284.sCurve_mono_bands`,
  `Papers.arxiv_2203_14284.sCurve_antitone_rows`: LSH parameter tuning laws (`subsec:optBR`).
* `Papers.arxiv_2203_14284.calcH_nonneg`, `Papers.arxiv_2203_14284.calcH_lt_maxVal`: range
  invariants of `CalcH` (Algorithm 3).
-/

public section

namespace Papers.arxiv_2203_14284

open Cslib.Probability

/-! ### Section 2.1: Entity resolution (ER) -/

section EntityResolution

variable {R : Type*}

/-- The equality indicator $Eq(s, r) \in \{0, 1\}$ from Section 2 (`main.tex:317`). -/
def eqIndicator [DecidableEq R] (s r : R) : ℕ :=
  if s = r then 1 else 0

@[simp]
theorem eqIndicator_eq_one_iff [DecidableEq R] (s r : R) :
    eqIndicator s r = 1 ↔ s = r := by
  simp [eqIndicator]

@[simp]
theorem eqIndicator_eq_zero_iff [DecidableEq R] (s r : R) :
    eqIndicator s r = 0 ↔ s ≠ r := by
  simp [eqIndicator]

/-- The similarity indicator $I^\mu_t : \mathcal{R} \times \mathcal{R} \to \{0, 1\}$ returning `1`
when $\mu(s, r) \ge t$ and `0` otherwise (`main.tex:321-328`). -/
noncomputable def similarityIndicator (μ : R → R → ℝ) (t : ℝ) (s r : R) : ℕ :=
  by
    classical
    exact if t ≤ μ s r then 1 else 0

theorem similarityIndicator_eq_one_iff (μ : R → R → ℝ) (t : ℝ) (s r : R) :
    similarityIndicator μ t s r = 1 ↔ t ≤ μ s r := by
  classical
  simp [similarityIndicator]

theorem similarityIndicator_eq_zero_iff (μ : R → R → ℝ) (t : ℝ) (s r : R) :
    similarityIndicator μ t s r = 0 ↔ μ s r < t := by
  classical
  simp [similarityIndicator]

/-- The finite set of matching edges between datasets $D_s$ and $D_r$ under similarity indicator
`ind` (`main.tex:330`). -/
def erEdges (ind : R → R → ℕ) [DecidablePred (fun p : R × R ↦ ind p.1 p.2 = 1)]
    (D_s D_r : Finset R) : Finset (R × R) :=
  (D_s ×ˢ D_r).filter fun p ↦ ind p.1 p.2 = 1

theorem mem_erEdges_iff (ind : R → R → ℕ) [DecidablePred (fun p : R × R ↦ ind p.1 p.2 = 1)]
    (D_s D_r : Finset R) (u v : R) :
    (u, v) ∈ erEdges ind D_s D_r ↔ u ∈ D_s ∧ v ∈ D_r ∧ ind u v = 1 := by
  simp [erEdges, and_assoc]

/-- The bipartite entity-resolution graph $G = (U, V, E)$ on vertex parts $U = D_s$ and $V = D_r$
where an edge links $u \in D_s$ and $v \in D_r$ iff `ind u v = 1` (`main.tex:330`). -/
def erBipartiteGraph (ind : R → R → ℕ) (D_s D_r : Finset R) :
    SimpleGraph (D_s ⊕ D_r) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inr v => ind u.1 v.1 = 1
    | Sum.inr v, Sum.inl u => ind u.1 v.1 = 1
    | _, _ => False
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by
    cases x <;> exact h⟩

theorem erBipartiteGraph_adj_inl_inr (ind : R → R → ℕ) (D_s D_r : Finset R)
    (u : D_s) (v : D_r) :
    (erBipartiteGraph ind D_s D_r).Adj (Sum.inl u) (Sum.inr v) ↔ ind u.1 v.1 = 1 :=
  Iff.rfl

/-- The entity-resolution graph `erBipartiteGraph` is 2-colorable (bipartite), with the two parts
corresponding to $D_s$ (`false`) and $D_r$ (`true`). -/
theorem erBipartiteGraph_isBipartite (ind : R → R → ℕ) (D_s D_r : Finset R) :
    (erBipartiteGraph ind D_s D_r).IsBipartite := by
  refine ⟨⟨Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ (1 : Fin 2)), ?_⟩⟩
  intro x y h
  cases x <;> cases y <;> simp_all [erBipartiteGraph]

end EntityResolution

/-! ### Section 2.2: $k$-Shingles, Jaccard index, Min-Hash, and LSH -/

section ShinglesAndJaccard

variable {α : Type*}

/-- The ordered list of all overlapping contiguous $k$-shingles (length-$k$ sublists) of a list
`s` (`main.tex:344,883`). Returns the empty list when `k = 0` or `s.length < k`. -/
def shingleList (k : ℕ) (s : List α) : List (List α) :=
  if k = 0 then []
  else (List.range (s.length + 1 - k)).map fun i ↦ (s.drop i).take k

theorem shingleList_zero (s : List α) : shingleList 0 s = [] := by
  simp [shingleList]

theorem length_shingleList {k : ℕ} (hk : 0 < k) (s : List α) :
    (shingleList k s).length = s.length + 1 - k := by
  simp [shingleList, hk.ne']

theorem mem_shingleList_length {k : ℕ} {s sh : List α} (h : sh ∈ shingleList k s) :
    sh.length = k := by
  by_cases hk : k = 0
  · simp [shingleList, hk] at h
  · simp only [shingleList, hk, ↓reduceIte, List.mem_map, List.mem_range] at h
    obtain ⟨i, hi, rfl⟩ := h
    rw [List.length_take, List.length_drop]
    omega

/-- The finite set of $k$-shingles extracted from a list `s` (`main.tex:344`). -/
def shingles [DecidableEq α] (k : ℕ) (s : List α) : Finset (List α) :=
  (shingleList k s).toFinset

/-- The Jaccard similarity coefficient $J(S, R) = |S \cap R| / |S \cup R|$ (with $J(\emptyset,
\emptyset) = 1$), directly referencing `Cslib.Probability.jaccard` (`main.tex:345-347`). -/
public abbrev jaccardIndex [DecidableEq α] (S R : Finset α) : ℚ :=
  Cslib.Probability.jaccard S R

/-- Equation (1) (`eq:Jaccard`, `main.tex:345-347`): for sets with nonempty union,
$J(S, R) = |S \cap R| / |S \cup R|$. -/
theorem jaccardIndex_eq_div [DecidableEq α] {S R : Finset α} (h : (S ∪ R).Nonempty) :
    jaccardIndex S R = ((S ∩ R).card : ℚ) / (S ∪ R).card :=
  Cslib.Probability.jaccard_eq_div h

/-- Appendix C.2.2 (`sec:scoring_prob`, `main.tex:802`): expressing the Jaccard index purely in
terms of $|S|$, $|R|$, and $|S \cap R|$ via $|S \cup R| = |S| + |R| - |S \cap R|$. -/
theorem jaccardIndex_eq_inter_div_add_sub [DecidableEq α] {S R : Finset α}
    (h : (S ∪ R).Nonempty) :
    jaccardIndex S R =
      ((S ∩ R).card : ℚ) / ((S.card : ℚ) + (R.card : ℚ) - ((S ∩ R).card : ℚ)) := by
  rw [jaccardIndex_eq_div h]
  have hcard : ((S ∪ R).card : ℚ) + ((S ∩ R).card : ℚ) = (S.card : ℚ) + (R.card : ℚ) := by
    exact_mod_cast Finset.card_union_add_card_inter S R
  have hden : ((S ∪ R).card : ℚ) = (S.card : ℚ) + (R.card : ℚ) - ((S ∩ R).card : ℚ) := by
    linarith
  rw [hden]

/-- Example 1 (`main.tex:350-367`): normalized record `s = "sunset blvd los angeles"`. -/
def example1RecordS : List Char := "sunset blvd los angeles".toList

/-- Example 1 (`main.tex:350-367`): normalized record `r = "sunet blvd los angeles"`. -/
def example1RecordR : List Char := "sunet blvd los angeles".toList

/-- Example 1 (`main.tex:361`): the two normalized strings yield `19` and `18` distinct
$5$-shingles, respectively. -/
theorem example1_shingles5_card :
    (shingles 5 example1RecordS).card = 19 ∧ (shingles 5 example1RecordR).card = 18 := by
  decide

/-- Example 1 (`main.tex:366`): for $k = 5$, the Jaccard index is $15/22$. -/
theorem example1_jaccard5 :
    jaccardIndex (shingles 5 example1RecordS) (shingles 5 example1RecordR) = 15 / 22 := by
  have hne : (shingles 5 example1RecordS ∪ shingles 5 example1RecordR).Nonempty := by decide
  have hinter : (shingles 5 example1RecordS ∩ shingles 5 example1RecordR).card = 15 := by decide
  have hunion : (shingles 5 example1RecordS ∪ shingles 5 example1RecordR).card = 22 := by decide
  rw [jaccardIndex_eq_div hne, hinter, hunion]
  norm_num

/-- Example 1 (`main.tex:366`): for $k = 11$, the Jaccard index is $9/16 = 0.5625$. -/
theorem example1_jaccard11 :
    jaccardIndex (shingles 11 example1RecordS) (shingles 11 example1RecordR) = 9 / 16 := by
  have hne : (shingles 11 example1RecordS ∪ shingles 11 example1RecordR).Nonempty := by decide
  have hinter : (shingles 11 example1RecordS ∩ shingles 11 example1RecordR).card = 9 := by decide
  have hunion : (shingles 11 example1RecordS ∪ shingles 11 example1RecordR).card = 16 := by decide
  rw [jaccardIndex_eq_div hne, hinter, hunion]
  norm_num

end ShinglesAndJaccard

/-! ### Min-Hash, Banded LSH, and Observations 1 & 2 -/

section MinHashAndLSH

/-- Min-Hash of a finite shingle set under a ranking permutation $\sigma$ (`main.tex:371-376`),
directly referencing `Cslib.Probability.minHash`. -/
public abbrev minHash {α : Type*} [LinearOrder α] (σ : Equiv.Perm α) (S : Finset α) :
    WithTop α :=
  Cslib.Probability.minHash σ S

/-- Min-Hash of a finite shingle set under an arbitrary hash function $H : \alpha \to \beta$ into
a linearly ordered digest type (`main.tex:371-376`): $\texttt{MinH}^H_k(s) = \min_{e \in S} H(e)$,
returning `⊤` on the empty shingle set. -/
def minHashOfHash {α β : Type*} [LinearOrder β] (H : α → β) (S : Finset α) : WithTop β :=
  S.inf fun e ↦ (H e : WithTop β)

theorem minHashOfHash_empty {α β : Type*} [LinearOrder β] (H : α → β) :
    minHashOfHash H ∅ = ⊤ :=
  Finset.inf_empty

theorem minHashOfHash_perm_eq {α : Type*} [LinearOrder α] (σ : Equiv.Perm α) (S : Finset α) :
    minHashOfHash σ S = minHash σ S := by
  rw [minHashOfHash, minHash, Cslib.Probability.minHash]

/-- **Observation 1** (`obs:mihashjac`, `main.tex:379-382`): under a uniformly random ranking
permutation on the shingle universe, two shingle sets have equal Min-Hash values with probability
equal to their Jaccard similarity, directly referencing
`Cslib.Probability.collisionProb_minHash`. -/
theorem observation_minHash_jaccard {α : Type*} [LinearOrder α] [Fintype α]
    (S R : Finset α) :
    collisionProb (PMF.uniformOfFintype (Equiv.Perm α)) minHash S R = jaccardIndex S R :=
  Cslib.Probability.collisionProb_minHash S R

/-- Record-level specialization of Observation 1 (`obs:mihashjac`, `main.tex:379-382`): given a
shingle-extraction map `shinglesOf : Rec → Finset α`, two records agree in Min-Hash with
probability equal to the Jaccard similarity of their shingle sets. -/
theorem observation_minHash_records {Rec α : Type*} [LinearOrder α] [Fintype α]
    (shinglesOf : Rec → Finset α) (s r : Rec) :
    collisionProb (PMF.uniformOfFintype (Equiv.Perm α))
        (fun σ x ↦ minHash σ (shinglesOf x)) s r =
      jaccardIndex (shinglesOf s) (shinglesOf r) :=
  observation_minHash_jaccard (shinglesOf s) (shinglesOf r)

/-- A single LSH band $b_j(s)$ consisting of $R$ Min-Hash digests (`main.tex:386-390`). -/
def lshBand {α β : Type*} [LinearOrder β] {R : ℕ}
    (H : Fin R → α → β) (S : Finset α) : Fin R → WithTop β :=
  fun r ↦ minHashOfHash (H r) S

/-- The LSH signature vector `[G(b_1(s)), ..., G(b_B(s))]` of length $B$ (`main.tex:386-400`). -/
def lshSignature {α β γ : Type*} [LinearOrder β] {B R : ℕ}
    (H : Fin B → Fin R → α → β) (G : (Fin R → WithTop β) → γ) (S : Finset α) : Fin B → γ :=
  fun j ↦ G (lshBand (H j) S)

/-- The ordered list representation of `lshSignature` (`main.tex:391-399`). -/
def lshSignatureList {α β γ : Type*} [LinearOrder β] {B R : ℕ}
    (H : Fin B → Fin R → α → β) (G : (Fin R → WithTop β) → γ) (S : Finset α) : List γ :=
  List.ofFn (lshSignature H G S)

theorem length_lshSignatureList {α β γ : Type*} [LinearOrder β] {B R : ℕ}
    (H : Fin B → Fin R → α → β) (G : (Fin R → WithTop β) → γ) (S : Finset α) :
    (lshSignatureList H G S).length = B :=
  List.length_ofFn

/-- The LSH match indicator `LSHMatch(s, r) ∈ {0, 1}` returning `1` iff the two LSH tuples share at
least one band signature at the same band index (`main.tex:402-410`). -/
def lshMatch {γ : Type*} [DecidableEq γ] {B : ℕ} (sig_s sig_r : Fin B → γ) : ℕ :=
  if 1 ≤ ∑ j : Fin B, eqIndicator (sig_s j) (sig_r j) then 1 else 0

theorem lshMatch_eq_one_iff {γ : Type*} [DecidableEq γ] {B : ℕ} (sig_s sig_r : Fin B → γ) :
    lshMatch sig_s sig_r = 1 ↔ ∃ j : Fin B, sig_s j = sig_r j := by
  unfold lshMatch
  constructor
  · intro h
    have hsum : 1 ≤ ∑ j : Fin B, eqIndicator (sig_s j) (sig_r j) := by
      split_ifs at h with hs
      · exact hs
    by_contra hne
    push Not at hne
    have hzero : ∑ j : Fin B, eqIndicator (sig_s j) (sig_r j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ (eqIndicator_eq_zero_iff _ _).2 (hne j)
    omega
  · rintro ⟨j, hj⟩
    have hsum : 1 ≤ ∑ i : Fin B, eqIndicator (sig_s i) (sig_r i) := by
      calc 1 = eqIndicator (sig_s j) (sig_r j) := ((eqIndicator_eq_one_iff _ _).2 hj).symm
        _ ≤ ∑ i : Fin B, eqIndicator (sig_s i) (sig_r i) :=
          Finset.single_le_sum (f := fun i ↦ eqIndicator (sig_s i) (sig_r i))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    simp [hsum]

theorem lshMatch_eq_zero_iff {γ : Type*} [DecidableEq γ] {B : ℕ} (sig_s sig_r : Fin B → γ) :
    lshMatch sig_s sig_r = 0 ↔ ∀ j : Fin B, sig_s j ≠ sig_r j := by
  unfold lshMatch
  split_ifs with h
  · constructor
    · intro h0; cases h0
    · intro hall
      have hzero : ∑ j : Fin B, eqIndicator (sig_s j) (sig_r j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ (eqIndicator_eq_zero_iff _ _).2 (hall j)
      rw [hzero] at h
      omega
  · constructor
    · intro _ j hj
      apply h
      calc 1 = eqIndicator (sig_s j) (sig_r j) := ((eqIndicator_eq_one_iff _ _).2 hj).symm
        _ ≤ ∑ i : Fin B, eqIndicator (sig_s i) (sig_r i) :=
          Finset.single_le_sum (f := fun i ↦ eqIndicator (sig_s i) (sig_r i))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    · intro _; rfl

theorem lshMatch_comm {γ : Type*} [DecidableEq γ] {B : ℕ} (sig_s sig_r : Fin B → γ) :
    lshMatch sig_s sig_r = lshMatch sig_r sig_s := by
  unfold lshMatch
  have hsum : (∑ j : Fin B, eqIndicator (sig_s j) (sig_r j)) =
      ∑ j : Fin B, eqIndicator (sig_r j) (sig_s j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [eqIndicator, eq_comm]
  rw [hsum]

theorem lshMatch_injective_comp {γ δ : Type*} [DecidableEq γ] [DecidableEq δ] {B : ℕ}
    {G : γ → δ} (hG : Function.Injective G) (sig_s sig_r : Fin B → γ) :
    lshMatch (fun j ↦ G (sig_s j)) (fun j ↦ G (sig_r j)) = lshMatch sig_s sig_r := by
  unfold lshMatch
  have hsum : (∑ j : Fin B, eqIndicator (G (sig_s j)) (G (sig_r j))) =
      ∑ j : Fin B, eqIndicator (sig_s j) (sig_r j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [eqIndicator, hG.eq_iff]
  rw [hsum]

/-- Post-composing a keyed hash family with an injective signature function `G` preserves its
OR-collision probability. -/
theorem orCollisionProb_comp_injective {ι X Y Z : Type*} (seed : PMF ι) (hash : ι → X → Y)
    {G : Y → Z} (hG : Function.Injective G) (B : ℕ) (x y : X) :
    orCollisionProb seed (fun i a ↦ G (hash i a)) B x y = orCollisionProb seed hash B x y := by
  rw [orCollisionProb_eq, orCollisionProb_eq]
  congr 3
  simp only [collisionProb, hG.eq_iff]

/-- **Observation 2** (`eq:P_J`, `main.tex:412-417`): with $B$ independent bands of $R$ independent
Min-Hash permutations and a collision-free (injective) band signature hash $G$, the probability
that `LSHMatch(s, r) = 1` equals $1 - (1 - J(S, R)^R)^B$. Directly builds on
`Cslib.Probability.orCollisionProb_andHash_minHash`. -/
theorem observation_lshMatch_prob {α γ : Type*} [LinearOrder α] [Fintype α]
    (R B : ℕ) {G : (Fin R → WithTop α) → γ} (hG : Function.Injective G) (S Rset : Finset α) :
    orCollisionProb (PMF.iid (PMF.uniformOfFintype (Equiv.Perm α)) R)
        (fun perms A ↦ G (andHash minHash R perms A)) B S Rset =
      1 - (1 - (jaccardIndex S Rset : ℝ) ^ R) ^ B := by
  rw [orCollisionProb_comp_injective _ _ hG,
    Cslib.Probability.orCollisionProb_andHash_minHash R B S Rset, sCurve]

/-! ### Appendix C: S-curve parameter tuning and Wald confidence interval (`eq:95conf2`) -/

/-- Appendix C.1 (`subsec:optBR`, `main.tex:782`): for fixed $J \in [0, 1]$ and $R$, increasing
the number of bands $B$ increases the match probability $F(J) = 1 - (1 - J^R)^B$. -/
@[gcongr]
theorem sCurve_mono_bands {R B₁ B₂ : ℕ} {J : ℝ} (hJ0 : 0 ≤ J) (hJ1 : J ≤ 1) (hB : B₁ ≤ B₂) :
    sCurve R B₁ J ≤ sCurve R B₂ J := by
  simp only [sCurve]
  have h1 : 0 ≤ 1 - J ^ R := sub_nonneg.2 (pow_le_one₀ hJ0 hJ1)
  have h2 : 1 - J ^ R ≤ 1 := sub_le_self 1 (pow_nonneg hJ0 R)
  have hpow : (1 - J ^ R) ^ B₂ ≤ (1 - J ^ R) ^ B₁ := pow_le_pow_of_le_one h1 h2 hB
  linarith

/-- Appendix C.1 (`subsec:optBR`, `main.tex:782`): for fixed $J \in [0, 1]$ and $B$, increasing
the number of rows $R$ per band decreases the match probability $F(J) = 1 - (1 - J^R)^B$. -/
theorem sCurve_antitone_rows {R₁ R₂ B : ℕ} {J : ℝ} (hJ0 : 0 ≤ J) (hJ1 : J ≤ 1) (hR : R₁ ≤ R₂) :
    sCurve R₂ B J ≤ sCurve R₁ B J := by
  simp only [sCurve]
  have hpowR : J ^ R₂ ≤ J ^ R₁ := pow_le_pow_of_le_one hJ0 hJ1 hR
  have h1 : 0 ≤ 1 - J ^ R₁ := sub_nonneg.2 (pow_le_one₀ hJ0 hJ1)
  have h2 : 1 - J ^ R₁ ≤ 1 - J ^ R₂ := sub_le_sub_left hpowR 1
  have hpowB : (1 - J ^ R₁) ^ B ≤ (1 - J ^ R₂) ^ B := pow_le_pow_left₀ h1 h2 B
  linarith

/-- Appendix C.2.1 (`eq:95conf2`, `main.tex:791-796`): lower and upper endpoints of the binomial
confidence interval for the Jaccard index given $h$ matching bands out of $B$ bands of $R$ rows
(with $z = 1.96$ for a $95\%$ interval). -/
noncomputable def jaccardConfidenceInterval (B R h : ℕ) (z : ℝ) : ℝ × ℝ :=
  let t : ℕ := B - h
  let margin : ℝ := z * Real.sqrt ((t : ℝ) * ((h : ℝ) / (B : ℝ) ^ 3))
  let lo : ℝ := |((h : ℝ) / (B : ℝ)) - margin| ^ ((1 : ℝ) / (R : ℝ))
  let hi : ℝ := |((h : ℝ) / (B : ℝ)) + margin| ^ ((1 : ℝ) / (R : ℝ))
  (lo, hi)

/-- The radicand $t \cdot h / B^3$ in Eq. `eq:95conf2` equals the standard binomial variance
estimator $\hat p (1 - \hat p) / B$ where $\hat p = h / B$ and $t = B - h$. -/
theorem confidence_radicand_eq_binomial_var {B h : ℕ} (hB : 0 < B) (hh : h ≤ B) :
    ((B - h : ℕ) : ℝ) * ((h : ℝ) / (B : ℝ) ^ 3) =
      ((h : ℝ) / (B : ℝ)) * (1 - (h : ℝ) / (B : ℝ)) / (B : ℝ) := by
  have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hB.ne'
  rw [Nat.cast_sub hh]
  field_simp [hB0]

theorem jaccardConfidenceInterval_nonneg (B R h : ℕ) (z : ℝ) :
    0 ≤ (jaccardConfidenceInterval B R h z).1 ∧ 0 ≤ (jaccardConfidenceInterval B R h z).2 := by
  unfold jaccardConfidenceInterval
  exact ⟨Real.rpow_nonneg (abs_nonneg _) _, Real.rpow_nonneg (abs_nonneg _) _⟩

theorem jaccardConfidenceInterval_lo_le_hi {B R h : ℕ} {z : ℝ} (hz : 0 ≤ z) :
    (jaccardConfidenceInterval B R h z).1 ≤ (jaccardConfidenceInterval B R h z).2 := by
  unfold jaccardConfidenceInterval
  have hp : 0 ≤ (h : ℝ) / (B : ℝ) := by positivity
  have hm : 0 ≤ z * Real.sqrt (((B - h : ℕ) : ℝ) * ((h : ℝ) / (B : ℝ) ^ 3)) := by positivity
  have habs : |(h : ℝ) / (B : ℝ) - z * Real.sqrt (((B - h : ℕ) : ℝ) * ((h : ℝ) / (B : ℝ) ^ 3))| ≤
      |(h : ℝ) / (B : ℝ) + z * Real.sqrt (((B - h : ℕ) : ℝ) * ((h : ℝ) / (B : ℝ) ^ 3))| := by
    rw [abs_of_nonneg (add_nonneg hp hm), abs_le]
    constructor <;> linarith
  exact Real.rpow_le_rpow (abs_nonneg _) habs (by positivity)

/-! ### Appendix E: Field-group LSH implementation (Algorithms 1–3) -/

section Algorithms

/-- One entry `(F, k, w)` of the field-group configuration `conf` in Algorithm 1
(`alg:lsh-REC`, `main.tex:857`). -/
@[ext] structure FieldGroupSpec (Field : Type*) where
  /-- Ordered list of field names concatenated into this field group. -/
  fields : List Field
  /-- Shingle length $k$. -/
  shingleLen : ℕ
  /-- Relative weight $w$. -/
  weight : ℕ

/-- One entry `(s, k, w)` of the field-group data structure `FG` (`main.tex:849,866`). -/
@[ext] structure FieldGroupEntry (α : Type*) where
  /-- Concatenated string (as a list of characters/symbols) of the field group. -/
  text : List α
  /-- Shingle length $k$. -/
  shingleLen : ℕ
  /-- Relative weight $w$. -/
  weight : ℕ

/-- Algorithm 1 (`alg:lsh-REC`, Lines 2–7, `main.tex:859-867`): builds the field-group data
structure `FG` by concatenating record fields in each configured group. -/
def buildFieldGroup {Field α : Type*} (record : Field → List α)
    (conf : List (FieldGroupSpec Field)) : List (FieldGroupEntry α) :=
  conf.map fun spec ↦
    { text := (spec.fields.map record).flatten
      shingleLen := spec.shingleLen
      weight := spec.weight }

/-- Algorithm 2 (`alg:get-shingles`, `main.tex:874-890`): extracts the ordered list of weighted
$k$-shingles `(sh, w)` from a field-group data structure `FG`. -/
def getWeightedShingles {α : Type*} (fg : List (FieldGroupEntry α)) :
    List (List α × ℕ) :=
  fg.flatMap fun entry ↦
    (shingleList entry.shingleLen entry.text).map fun sh ↦ (sh, entry.weight)

theorem mem_getWeightedShingles_iff {α : Type*} (fg : List (FieldGroupEntry α))
    (sh : List α) (w : ℕ) :
    (sh, w) ∈ getWeightedShingles fg ↔
      ∃ entry ∈ fg, sh ∈ shingleList entry.shingleLen entry.text ∧ entry.weight = w := by
  simp only [getWeightedShingles, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨entry, hentry, sh', hsh', rfl, rfl⟩
    exact ⟨entry, hentry, hsh', rfl⟩
  · rintro ⟨entry, hentry, hsh, rfl⟩
    exact ⟨entry, hentry, sh, hsh, rfl, rfl⟩

/-- The Mersenne prime constant $MP = 2^{61} - 1$ from Algorithm 3 (`alg:lsh-FG`,
`main.tex:896`). -/
def mersennePrime61 : ℕ := 2 ^ 61 - 1

/-- The $32$-bit hash modulus $maxVal = 2^{32}$ from Algorithm 3 (`alg:lsh-FG`, `main.tex:896`). -/
def maxVal32 : ℕ := 2 ^ 32

/-- The weighted hash-dropping calculation `CalcH(h, c, d, w)` from Algorithm 3 (`alg:lsh-FG`,
Lines 1–3, `main.tex:899-904`): reduces `(h * c + d) mod MP` modulo `maxVal32` and applies
$maxVal \cdot (1 - (1 - h' / maxVal)^{1/w})$. -/
noncomputable def calcH (h c d w : ℕ) : ℝ :=
  let h' : ℕ := ((h * c + d) % mersennePrime61) % maxVal32
  (maxVal32 : ℝ) * (1 - (1 - (h' : ℝ) / (maxVal32 : ℝ)) ^ ((1 : ℝ) / (w : ℝ)))

theorem calcH_nonneg {h c d w : ℕ} (hw : 0 < w) : 0 ≤ calcH h c d w := by
  unfold calcH
  set h' : ℕ := ((h * c + d) % mersennePrime61) % maxVal32
  have hmax : (0 : ℝ) < (maxVal32 : ℝ) := by norm_num [maxVal32]
  have hh'lt : h' < maxVal32 := Nat.mod_lt _ (by norm_num [maxVal32])
  have hratio_nonneg : 0 ≤ (h' : ℝ) / (maxVal32 : ℝ) := by positivity
  have hratio_lt : (h' : ℝ) / (maxVal32 : ℝ) < 1 := by
    rw [div_lt_one hmax]
    exact_mod_cast hh'lt
  have hbase_pos : 0 < 1 - (h' : ℝ) / (maxVal32 : ℝ) := by linarith
  have hbase_le : 1 - (h' : ℝ) / (maxVal32 : ℝ) ≤ 1 := by linarith
  have hexp_pos : (0 : ℝ) < (1 : ℝ) / (w : ℝ) := by positivity
  have hrpow_le : (1 - (h' : ℝ) / (maxVal32 : ℝ)) ^ ((1 : ℝ) / (w : ℝ)) ≤ 1 :=
    Real.rpow_le_one hbase_pos.le hbase_le hexp_pos.le
  exact mul_nonneg hmax.le (sub_nonneg.2 hrpow_le)

theorem calcH_lt_maxVal (h c d w : ℕ) : calcH h c d w < (maxVal32 : ℝ) := by
  unfold calcH
  set h' : ℕ := ((h * c + d) % mersennePrime61) % maxVal32
  have hmax : (0 : ℝ) < (maxVal32 : ℝ) := by norm_num [maxVal32]
  have hh'lt : h' < maxVal32 := Nat.mod_lt _ (by norm_num [maxVal32])
  have hratio_lt : (h' : ℝ) / (maxVal32 : ℝ) < 1 := by
    rw [div_lt_one hmax]
    exact_mod_cast hh'lt
  have hbase_pos : 0 < 1 - (h' : ℝ) / (maxVal32 : ℝ) := by linarith
  have hrpow_pos : 0 < (1 - (h' : ℝ) / (maxVal32 : ℝ)) ^ ((1 : ℝ) / (w : ℝ)) :=
    Real.rpow_pos_of_pos hbase_pos _
  nlinarith

/-- Algorithm 3 (`alg:lsh-FG`, Lines 6–15, `main.tex:909-924`): computes `B` band signatures from
weighted shingles using per-band linear hash parameters `(C, D)` and band signature hash
`bandHash`. Returns `⊤` in a row when `getWeightedShingles fg` is empty. -/
noncomputable def lshFG {α γ : Type*} {B R : ℕ}
    (baseHash : List α → ℕ)
    (bandHash : (Fin R → WithTop ℝ) → γ)
    (C D : Fin B → Fin R → ℕ)
    (fg : List (FieldGroupEntry α)) : Fin B → γ :=
  let wS := getWeightedShingles fg
  fun b ↦
    let M : Fin R → WithTop ℝ := fun r ↦
      wS.foldr (fun sw acc ↦ min ((calcH (baseHash sw.1) (C b r) (D b r) sw.2 : ℝ) : WithTop ℝ)
        acc) ⊤
    bandHash M

/-- Non-vacuity witness for `observation_lshMatch_prob` and `lshMatch` with `B = 25, R = 4`
matching Example 2 (`main.tex:420-423`). -/
theorem lsh_example_nonvacuous :
    ∃ (S Rset : Finset (Fin 4)),
      jaccardIndex S Rset = 2 / 3 ∧
      orCollisionProb (PMF.iid (PMF.uniformOfFintype (Equiv.Perm (Fin 4))) 4)
        (fun perms A ↦ andHash minHash 4 perms A) 25 S Rset =
        1 - (1 - ((2 : ℝ) / 3) ^ 4) ^ 25 := by
  have hj : jaccardIndex ({0, 1, 2} : Finset (Fin 4)) {0, 1} = 2 / 3 := by
    have hne : (({0, 1, 2} : Finset (Fin 4)) ∪ {0, 1}).Nonempty := by decide
    have hinter : (({0, 1, 2} : Finset (Fin 4)) ∩ {0, 1}).card = 2 := by decide
    have hunion : (({0, 1, 2} : Finset (Fin 4)) ∪ {0, 1}).card = 3 := by decide
    rw [jaccardIndex_eq_div hne, hinter, hunion]
    norm_num
  refine ⟨{0, 1, 2}, {0, 1}, hj, ?_⟩
  have h := observation_lshMatch_prob (α := Fin 4) 4 25 Function.injective_id {0, 1, 2} {0, 1}
  simpa [hj] using h

end Algorithms

end MinHashAndLSH

end Papers.arxiv_2203_14284
