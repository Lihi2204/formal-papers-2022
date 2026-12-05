module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ingebretson, "The Hausdorff and
   packing measure of some digital expansions", arXiv:2204.04725,
   https://arxiv.org/abs/2204.04725, DOI: https://doi.org/10.4064/aa220124-25-11. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_04725.Basic

/-!
# Clusters and Gaps of Level-$k$ Approximations

Clusters of type $(i, k)$, base-$n$ lexicographic word indexing, level-$k$ gap intervals, gap type
classification, and exact diameter and Lebesgue-measure formulas for restricted-digit Cantor set
approximations studied in Daniel Ingebretson, *The Hausdorff and packing measure of some digital
expansions* (`arXiv:2204.04725`), Section 3.1, verified under standard Lean axioms.

## Main declarations

* **Base-$n$ word indexing and clusters of type $(i, k)$**:
  `Papers.arxiv_2204_04725.wordNatVal`, `Papers.arxiv_2204_04725.wordOfNat`,
  `Papers.arxiv_2204_04725.cluster`, `Papers.arxiv_2204_04725.IsClusterOfType`,
  `Papers.arxiv_2204_04725.isClusterOfType_zero_iff`,
  `Papers.arxiv_2204_04725.cluster_eq_biUnion_basicInterval`,
  `Papers.arxiv_2204_04725.isClusterOfType_self_iff`,
  `Papers.arxiv_2204_04725.cluster_mem_basicUnionSet`,
  `Papers.arxiv_2204_04725.digitMeasure_cluster`,
  `Papers.arxiv_2204_04725.sInf_cluster`, `Papers.arxiv_2204_04725.sSup_cluster`.
* **Level-$k$ gap intervals, typed gaps, and Lemma 3.4**:
  `Papers.arxiv_2204_04725.levelComplement`, `Papers.arxiv_2204_04725.IsLevelGap`,
  `Papers.arxiv_2204_04725.IsGapOfType`, `Papers.arxiv_2204_04725.IsGapOfType.isLevelGap`,
  `Papers.arxiv_2204_04725.exists_isGapOfType_of_isLevelGap`,
  `Papers.arxiv_2204_04725.IsGapOfType.unique_type`,
  `Papers.arxiv_2204_04725.diam_of_isGapOfType`,
  `Papers.arxiv_2204_04725.volume_of_isGapOfType`.
* **Cluster diameter identity and Lemma 3.5**:
  `Papers.arxiv_2204_04725.cluster_gap_sum_eq_pow`,
  `Papers.arxiv_2204_04725.diam_cluster`,
  `Papers.arxiv_2204_04725.diam_of_isClusterOfType`.

## Source correspondence

* `main.tex` (`arXiv:2204.04725`):
  *  (Section 3.1, lines 258–275): `cluster`, `IsClusterOfType`,
    `isClusterOfType_zero_iff`, `cluster_eq_biUnion_basicInterval`, `isClusterOfType_self_iff`.
  *  & Remark (Section 3.1, lines 276–296): `levelComplement`, `IsLevelGap`,
    `IsGapOfType`, `IsGapOfType.isLevelGap`, `exists_isGapOfType_of_isLevelGap`,
    `adjacent_cluster_gap_same_parent`, `adjacent_cluster_gap_exists_type`.
  *  (Section 3.1, lines 298–329): `diam_of_isGapOfType`, `volume_of_isGapOfType`.
  * ,  (Section 3.1, lines 331–364): `cluster_gap_sum_eq_pow`,
    `diam_cluster`, `diam_of_isClusterOfType`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_04725

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### Section 1: Base-$n$ Lexicographic Word Indexing -/

section WordIndexing

/-- Base-$n$ integer index $\sum_{r=0}^{|w|-1} w_r n^{|w|-1-r} \in [0, n^{|w|})$ of a finite word
$w \in (\mathrm{Fin}\,n)^*$. -/
def wordNatVal {n : ℕ} : Dynamics.Word (Fin n) → ℕ
  | [] => 0
  | i :: u => (i : ℕ) * n ^ u.length + wordNatVal u

lemma wordNatVal_def {n : ℕ} (w : Dynamics.Word (Fin n)) :
    wordNatVal w = match w with
      | [] => 0
      | i :: u => (i : ℕ) * n ^ u.length + wordNatVal u := by
  cases w <;> rfl

@[simp, grind =]
lemma wordNatVal_nil {n : ℕ} : wordNatVal ([] : Dynamics.Word (Fin n)) = 0 := by rfl

@[simp, grind =]
lemma wordNatVal_cons {n : ℕ} (i : Fin n) (u : Dynamics.Word (Fin n)) :
    wordNatVal (i :: u) = (i : ℕ) * n ^ u.length + wordNatVal u := by rfl

/-- Concatenation formula for `wordNatVal`. -/
lemma wordNatVal_append {n : ℕ} (w u : Dynamics.Word (Fin n)) :
    wordNatVal (w ++ u) = wordNatVal w * n ^ u.length + wordNatVal u := by
  induction w with
  | nil => simp
  | cons i v ih =>
    simp only [List.cons_append, wordNatVal_cons, List.length_append, pow_add, ih]
    ring

/-- Strict upper bound `wordNatVal w < n ^ w.length`. -/
lemma wordNatVal_lt {n : ℕ} (w : Dynamics.Word (Fin n)) :
    wordNatVal w < n ^ w.length := by
  induction w with
  | nil => simp
  | cons i u ih =>
    rw [wordNatVal_cons, List.length_cons, pow_succ']
    calc (i : ℕ) * n ^ u.length + wordNatVal u
        < (i : ℕ) * n ^ u.length + n ^ u.length := Nat.add_lt_add_left ih _
      _ = ((i : ℕ) + 1) * n ^ u.length := by ring
      _ ≤ n * n ^ u.length := Nat.mul_le_mul_right _ i.isLt

/-- Length-`m` word over `Fin n` with base-$n$ integer index `a % n^m` (for `0 < n`). -/
def wordOfNat (n : ℕ) (hn : 0 < n) : ℕ → ℕ → Dynamics.Word (Fin n)
  | 0, _ => []
  | m + 1, a =>
    ⟨(a / n ^ m) % n, Nat.mod_lt _ hn⟩ :: wordOfNat n hn m (a % n ^ m)

lemma wordOfNat_def (n : ℕ) (hn : 0 < n) (m a : ℕ) :
    wordOfNat n hn m a = match m with
      | 0 => []
      | m' + 1 => ⟨(a / n ^ m') % n, Nat.mod_lt _ hn⟩ :: wordOfNat n hn m' (a % n ^ m') := by
  cases m <;> rfl

@[simp, grind =]
lemma wordOfNat_zero (n : ℕ) (hn : 0 < n) (a : ℕ) : wordOfNat n hn 0 a = [] := by rfl

@[simp, grind =]
lemma length_wordOfNat {n : ℕ} (hn : 0 < n) (m a : ℕ) :
    (wordOfNat n hn m a).length = m := by
  induction m generalizing a with
  | zero => rfl
  | succ m' ih => simp [wordOfNat, ih]

/-- Right inverse `wordNatVal (wordOfNat n hn m a) = a` for `a < n ^ m`. -/
lemma wordNatVal_wordOfNat {n : ℕ} (hn : 0 < n) {m a : ℕ} (ha : a < n ^ m) :
    wordNatVal (wordOfNat n hn m a) = a := by
  induction m generalizing a with
  | zero => rw [pow_zero] at ha; simp; omega
  | succ m ih =>
    have hpow : 0 < n ^ m := Nat.pow_pos hn
    have hdiv_lt : a / n ^ m < n := by
      rw [Nat.div_lt_iff_lt_mul hpow]
      simpa [pow_succ'] using ha
    simp only [wordOfNat, wordNatVal_cons, length_wordOfNat,
      Nat.mod_eq_of_lt hdiv_lt, ih (Nat.mod_lt a hpow)]
    exact Nat.div_add_mod' a (n ^ m)

/-- Left inverse `wordOfNat n hn w.length (wordNatVal w) = w`. -/
lemma wordOfNat_wordNatVal {n : ℕ} (hn : 0 < n) (w : Dynamics.Word (Fin n)) :
    wordOfNat n hn w.length (wordNatVal w) = w := by
  induction w with
  | nil => rfl
  | cons i u ih =>
    have hpow : 0 < n ^ u.length := Nat.pow_pos hn
    have hu_lt := wordNatVal_lt u
    have hdiv : ((i : ℕ) * n ^ u.length + wordNatVal u) / n ^ u.length = (i : ℕ) := by
      rw [Nat.mul_comm (i : ℕ), Nat.mul_add_div hpow, Nat.div_eq_of_lt hu_lt, add_zero]
    have hmod : ((i : ℕ) * n ^ u.length + wordNatVal u) % n ^ u.length = wordNatVal u := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu_lt]
    simp only [List.length_cons, wordOfNat, wordNatVal_cons, hdiv, hmod,
      Nat.mod_eq_of_lt i.isLt, Fin.eta, ih]

/-- Injectivity of `wordNatVal` on words of equal length. -/
lemma wordNatVal_inj_of_length_eq {n : ℕ} {w₁ w₂ : Dynamics.Word (Fin n)}
    (hlen : w₁.length = w₂.length) (hval : wordNatVal w₁ = wordNatVal w₂) : w₁ = w₂ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · cases w₁ with
    | nil => symm; exact List.length_eq_zero_iff.mp hlen.symm
    | cons i _ => exact Fin.elim0 i
  · rw [← wordOfNat_wordNatVal hn w₁, ← wordOfNat_wordNatVal hn w₂, hlen, hval]

/-- Decomposition `digitWordVal l (w ++ u) = digitWordVal l w + l^{-|w|} digitWordVal l u`. -/
lemma digitWordVal_append {n : ℕ} (l : ℕ) (w u : Dynamics.Word (Fin n)) :
    digitWordVal l (w ++ u) = digitWordVal l w + (l : ℝ)⁻¹ ^ w.length * digitWordVal l u := by
  rw [digitWordVal_def, Dynamics.wordMap_append, Function.comp_apply, ← digitWordVal_def,
    wordMap_digitIFS_eq, add_comm]

/-- Upper bound `digitWordVal l w + l^{-|w|} ≤ 1` for `n ≤ l`. -/
private lemma digitWordVal_add_inv_pow_le_one {n l : ℕ} (hl : n ≤ l) (w : Dynamics.Word (Fin n)) :
    digitWordVal l w + (l : ℝ)⁻¹ ^ w.length ≤ 1 := by
  have hmem : digitWordVal l w + (l : ℝ)⁻¹ ^ w.length ∈ basicInterval n l w := by
    rw [basicInterval_eq_Icc]
    exact Set.right_mem_Icc.mpr (by linarith [show (0 : ℝ) ≤ (l : ℝ)⁻¹ ^ w.length by positivity])
  exact (basicInterval_subset_Icc hl w hmem).2

/-- Strict separation of `digitWordVal` under `wordNatVal w₁ < wordNatVal w₂` for equal-length
words when `n ≤ l` and `0 < l`. -/
lemma digitWordVal_add_le_of_wordNatVal_lt {n l : ℕ} (hl0 : 0 < l) (hl : n ≤ l)
    {w₁ w₂ : Dynamics.Word (Fin n)} (hlen : w₁.length = w₂.length)
    (hlt : wordNatVal w₁ < wordNatVal w₂) :
    digitWordVal l w₁ + (l : ℝ)⁻¹ ^ w₁.length ≤ digitWordVal l w₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => simp at hlt
    | cons _ _ => simp at hlen
  | cons i₁ u₁ ih =>
    cases w₂ with
    | nil => simp at hlen
    | cons i₂ u₂ =>
      have hlen' : u₁.length = u₂.length := Nat.succ.inj hlen
      have hl_pos : (0 : ℝ) < l := by exact_mod_cast hl0
      simp only [wordNatVal_cons, ← hlen'] at hlt
      rw [digitWordVal_cons, digitWordVal_cons, List.length_cons, pow_succ']
      rcases lt_or_eq_of_le (show (i₁ : ℕ) ≤ (i₂ : ℕ) by
        by_contra hgt
        push Not at hgt
        have h1 : (i₂ : ℕ) * n ^ u₁.length + n ^ u₁.length ≤ (i₁ : ℕ) * n ^ u₁.length := by
          simpa [Nat.succ_mul] using Nat.mul_le_mul_right (n ^ u₁.length) (Nat.succ_le_of_lt hgt)
        have h2 := wordNatVal_lt u₂
        rw [← hlen'] at h2
        omega) with hij | hij
      · have hij' : (i₁ : ℝ) + 1 ≤ i₂ := by exact_mod_cast hij
        have hu1 := digitWordVal_add_inv_pow_le_one hl u₁
        have hu2 := digitWordVal_nonneg l u₂
        rw [show (l : ℝ)⁻¹ * (l : ℝ)⁻¹ ^ u₁.length = (l : ℝ)⁻¹ ^ u₁.length / l by
          rw [div_eq_mul_inv, mul_comm], ← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hl_pos.le
      · have hij_real : (i₁ : ℝ) = i₂ := by exact_mod_cast hij
        have hlt_u : wordNatVal u₁ < wordNatVal u₂ := by
          rw [hij] at hlt; exact Nat.lt_of_add_lt_add_left hlt
        have h_ih := ih hlen' hlt_u
        rw [show (l : ℝ)⁻¹ * (l : ℝ)⁻¹ ^ u₁.length = (l : ℝ)⁻¹ ^ u₁.length / l by
          rw [div_eq_mul_inv, mul_comm], ← add_div, hij_real]
        exact div_le_div_of_nonneg_right (by linarith) hl_pos.le

/-- Strict monotonicity of `digitWordVal` with respect to `wordNatVal` on equal-length words for
`1 < l` and `n ≤ l`. -/
lemma digitWordVal_strictMono_wordNatVal {n l : ℕ} (hl1 : 1 < l) (hl : n ≤ l)
    {w₁ w₂ : Dynamics.Word (Fin n)} (hlen : w₁.length = w₂.length)
    (hlt : wordNatVal w₁ < wordNatVal w₂) :
    digitWordVal l w₁ < digitWordVal l w₂ := by
  have hpow : 0 < (l : ℝ)⁻¹ ^ w₁.length := by positivity
  linarith [digitWordVal_add_le_of_wordNatVal_lt (zero_lt_one.trans hl1) hl hlen hlt]

/-- Order isomorphism equivalence `digitWordVal l w₁ < digitWordVal l w₂ ↔ wordNatVal w₁ <
wordNatVal w₂` on words of the same length. -/
lemma digitWordVal_lt_iff_wordNatVal_lt {n l : ℕ} (hl1 : 1 < l) (hl : n ≤ l)
    {w₁ w₂ : Dynamics.Word (Fin n)} (hlen : w₁.length = w₂.length) :
    digitWordVal l w₁ < digitWordVal l w₂ ↔ wordNatVal w₁ < wordNatVal w₂ := by
  constructor
  · intro h
    rcases lt_trichotomy (wordNatVal w₁) (wordNatVal w₂) with hlt | heq | hgt
    · exact hlt
    · rw [wordNatVal_inj_of_length_eq hlen heq] at h; exact absurd h (lt_irrefl _)
    · exact absurd (digitWordVal_strictMono_wordNatVal hl1 hl hlen.symm hgt) (not_lt_of_gt h)
  · exact digitWordVal_strictMono_wordNatVal hl1 hl hlen

end WordIndexing

/-! ### Section 2: Clusters of Type $(i, k)$ -/

section Clusters

/-- The cluster of type $(i, |\tau| + i)$ with common prefix $\tau$:
$\bigcup_{\omega \in (\mathrm{Fin}\,n)^i} \phi_{\tau \omega}([0, 1])$. -/
noncomputable def cluster (n l i : ℕ) (τ : Dynamics.Word (Fin n)) : Set ℝ :=
  ⋃ ω ∈ Dynamics.wordsOfLengthFinset (Fin n) i, basicInterval n l (τ ++ ω)

lemma cluster_def (n l i : ℕ) (τ : Dynamics.Word (Fin n)) :
    cluster n l i τ =
      ⋃ ω ∈ Dynamics.wordsOfLengthFinset (Fin n) i, basicInterval n l (τ ++ ω) := by rfl

/-- Explicit union representation of a cluster over all length-$i$ suffix words. -/
lemma cluster_eq_biUnion_basicInterval (n l i : ℕ) (τ : Dynamics.Word (Fin n)) :
    cluster n l i τ =
      ⋃ ω ∈ Dynamics.wordsOfLengthFinset (Fin n) i, basicInterval n l (τ ++ ω) := by rfl

@[simp, grind =]
lemma mem_cluster_iff {n l i : ℕ} {τ : Dynamics.Word (Fin n)} {x : ℝ} :
    x ∈ cluster n l i τ ↔
      ∃ ω : Dynamics.Word (Fin n), ω.length = i ∧ x ∈ basicInterval n l (τ ++ ω) := by
  simp [cluster_def]

/-- Self-similar image characterization: `cluster n l i τ = φ_τ '' O_i`. -/
theorem cluster_eq_wordMap_image_levelUnion (n l i : ℕ) (τ : Dynamics.Word (Fin n)) :
    cluster n l i τ = Dynamics.wordMap (digitIFS n l) τ '' levelUnion n l i := by
  ext x
  simp only [mem_cluster_iff, Set.mem_image, mem_levelUnion_iff, basicInterval_def]
  constructor
  · rintro ⟨ω, hω, y, hy, rfl⟩
    exact ⟨Dynamics.wordMap (digitIFS n l) ω y, ⟨ω, hω, y, hy, rfl⟩, by
      rw [Dynamics.wordMap_append]; rfl⟩
  · rintro ⟨_, ⟨ω, hω, y, hy, rfl⟩, rfl⟩
    exact ⟨ω, hω, y, hy, by rw [Dynamics.wordMap_append]; rfl⟩

@[simp, grind =]
lemma cluster_zero (n l : ℕ) (τ : Dynamics.Word (Fin n)) :
    cluster n l 0 τ = basicInterval n l τ := by
  rw [cluster_eq_wordMap_image_levelUnion, levelUnion_zero, basicInterval_def]

@[simp, grind =]
lemma cluster_nil (n l i : ℕ) :
    cluster n l i ([] : Dynamics.Word (Fin n)) = levelUnion n l i := by
  rw [cluster_eq_wordMap_image_levelUnion, Dynamics.wordMap_nil, Set.image_id]

/-- Decomposition of a cluster of type $(i + 1, k)$ into its $n$ child clusters of type $(i, k)$. -/
lemma cluster_succ_eq_iUnion (n l i : ℕ) (τ : Dynamics.Word (Fin n)) :
    cluster n l (i + 1) τ = ⋃ j : Fin n, cluster n l i (τ ++ [j]) := by
  rw [cluster_eq_wordMap_image_levelUnion, levelUnion_succ_eq_iUnion, Set.image_iUnion]
  congr 1; ext j
  rw [cluster_eq_wordMap_image_levelUnion, Dynamics.wordMap_append, Dynamics.wordMap_singleton,
    Set.image_comp]

/-- Predicate characterizing clusters of type $(i, k)$. -/
def IsClusterOfType (n l i k : ℕ) (U : Set ℝ) : Prop :=
  i ≤ k ∧ ∃ τ : Dynamics.Word (Fin n), τ.length = k - i ∧ U = cluster n l i τ

lemma isClusterOfType_def (n l i k : ℕ) (U : Set ℝ) :
    IsClusterOfType n l i k U =
      (i ≤ k ∧ ∃ τ : Dynamics.Word (Fin n), τ.length = k - i ∧ U = cluster n l i τ) := by rfl

@[simp, grind =]
lemma isClusterOfType_iff {n l i k : ℕ} {U : Set ℝ} :
    IsClusterOfType n l i k U ↔
      i ≤ k ∧ ∃ τ : Dynamics.Word (Fin n), τ.length = k - i ∧ U = cluster n l i τ := by rfl

/-- Clusters of type $(0, k)$ are precisely the level-$k$ basic intervals. -/
theorem isClusterOfType_zero_iff {n l k : ℕ} {U : Set ℝ} :
    IsClusterOfType n l 0 k U ↔
      ∃ w : Dynamics.Word (Fin n), w.length = k ∧ U = basicInterval n l w := by
  simp [isClusterOfType_iff, cluster_zero]

/-- The unique cluster of type $(k, k)$ is the level-$k$ union $O_k$. -/
theorem isClusterOfType_self_iff {n l k : ℕ} {U : Set ℝ} :
    IsClusterOfType n l k k U ↔ U = levelUnion n l k := by
  simp [isClusterOfType_iff, List.length_eq_zero_iff]

/-- Every cluster of type $(i, k)$ lies in $\mathfrak{B}_k$ when $n > 0$. -/
theorem cluster_mem_basicUnionSet {n l i k : ℕ} (hn : 0 < n) (hik : i ≤ k)
    {τ : Dynamics.Word (Fin n)} (hτ : τ.length = k - i) :
    cluster n l i τ ∈ basicUnionSet n l k := by
  classical
  let S : Finset (Dynamics.Word (Fin n)) :=
    (Dynamics.wordsOfLengthFinset (Fin n) i).image (fun ω ↦ τ ++ ω)
  rw [mem_basicUnionSet_iff]
  refine ⟨S, ?_, ?_, ?_⟩
  · exact ⟨τ ++ List.replicate i ⟨0, hn⟩, Finset.mem_image.mpr
      ⟨List.replicate i ⟨0, hn⟩, Dynamics.mem_wordsOfLengthFinset_iff.mpr List.length_replicate,
        rfl⟩⟩
  · intro w hw
    rcases Finset.mem_image.mp hw with ⟨ω, hω, rfl⟩
    rw [Dynamics.mem_wordsOfLengthFinset_iff, List.length_append, hτ,
      Dynamics.mem_wordsOfLengthFinset_iff.mp hω]
    omega
  · ext x
    simp only [mem_cluster_iff, mem_basicUnion_iff, S, Finset.mem_image,
      Dynamics.mem_wordsOfLengthFinset_iff]
    constructor
    · rintro ⟨ω, hω, hx⟩; exact ⟨τ ++ ω, ⟨ω, hω, rfl⟩, hx⟩
    · rintro ⟨_, ⟨ω, hω, rfl⟩, hx⟩; exact ⟨ω, hω, hx⟩

/-- Every cluster is compact. -/
theorem isCompact_cluster (n l i : ℕ) (τ : Dynamics.Word (Fin n)) :
    IsCompact (cluster n l i τ) := by
  rw [cluster_def]
  refine (Dynamics.wordsOfLengthFinset (Fin n) i).isCompact_biUnion fun ω _ ↦ ?_
  rw [basicInterval_eq_Icc]; exact isCompact_Icc

/-- Every cluster is closed. -/
theorem isClosed_cluster (n l i : ℕ) (τ : Dynamics.Word (Fin n)) :
    IsClosed (cluster n l i τ) :=
  (isCompact_cluster n l i τ).isClosed

/-- Every cluster lies in $[0, 1]$ when $n \le l$. -/
lemma cluster_subset_Icc_zero_one {n l : ℕ} (hl : n ≤ l) (i : ℕ) (τ : Dynamics.Word (Fin n)) :
    cluster n l i τ ⊆ Set.Icc (0 : ℝ) 1 := by
  intro x hx
  rcases mem_cluster_iff.mp hx with ⟨ω, _, hω⟩
  exact basicInterval_subset_Icc hl (τ ++ ω) hω

/-- Exact $\mu$-measure of a cluster: $\mu(\mathrm{cluster}(n, l, i, \tau)) = n^{-|\tau|}$. -/
theorem digitMeasure_cluster {n l : ℕ} (hn : 0 < n) (hl1 : 1 < l) (hl : n ≤ l) (i : ℕ)
    (τ : Dynamics.Word (Fin n)) :
    digitMeasure n l (cluster n l i τ) = (n : ℝ≥0∞)⁻¹ ^ τ.length := by
  have _ := isProbabilityMeasure_digitMeasure hn hl1
  have hOi_sub : levelUnion n l i ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [← levelUnion_zero n l]; exact antitone_levelUnion hl (Nat.zero_le i)
  have hμ_Oi : digitMeasure n l (levelUnion n l i) = 1 :=
    le_antisymm prob_le_one
      ((digitMeasure_digitCantorSet hn hl1 hl).symm.trans_le
        (measure_mono (digitCantorSet_subset_levelUnion hl1 hl i)))
  rw [cluster_eq_wordMap_image_levelUnion, digitMeasure_image_wordMap hn hl1 hl τ hOi_sub,
    hμ_Oi, mul_one]

/-- Exact diameter scaling $|\mathrm{cluster}(n, l, i, \tau)| = l^{-|\tau|} |O_i|$. -/
theorem diam_cluster_eq_pow_mul_diam_levelUnion {n l : ℕ} (hl : 1 < l) (i : ℕ)
    (τ : Dynamics.Word (Fin n)) :
    Metric.diam (cluster n l i τ) = (l : ℝ)⁻¹ ^ τ.length * Metric.diam (levelUnion n l i) := by
  rw [cluster_eq_wordMap_image_levelUnion]
  exact diam_wordMap_digitIFS_image hl τ (isCompact_levelUnion n l i).isBounded

/-- The left endpoint `digitWordVal l τ` lies in `cluster n l i τ` for $n > 0$. -/
lemma left_mem_cluster {n l : ℕ} (hn : 0 < n) (i : ℕ) (τ : Dynamics.Word (Fin n)) :
    digitWordVal l τ ∈ cluster n l i τ := by
  rw [cluster_eq_wordMap_image_levelUnion]
  exact ⟨0, zero_mem_levelUnion hn i, (digitWordVal_def l τ).symm⟩

private lemma diam_levelUnion_mem_levelUnion {n l : ℕ} (hn : 0 < n) (hl : 1 < l) (i : ℕ) :
    Metric.diam (levelUnion n l i) ∈ levelUnion n l i := by
  rw [diam_levelUnion hn hl i, ← sSup_levelUnion hn hl i]
  exact (isCompact_levelUnion n l i).sSup_mem ⟨0, zero_mem_levelUnion hn i⟩

/-- The right endpoint `digitWordVal l τ + l^{-|τ|} |O_i|` lies in `cluster n l i τ`. -/
lemma right_mem_cluster {n l : ℕ} (hn : 0 < n) (hl : 1 < l) (i : ℕ) (τ : Dynamics.Word (Fin n)) :
    digitWordVal l τ + (l : ℝ)⁻¹ ^ τ.length * Metric.diam (levelUnion n l i) ∈
      cluster n l i τ := by
  rw [cluster_eq_wordMap_image_levelUnion]
  refine ⟨Metric.diam (levelUnion n l i), diam_levelUnion_mem_levelUnion hn hl i, ?_⟩
  rw [wordMap_digitIFS_eq, add_comm]

/-- Containment of a cluster inside its bounding closed interval. -/
theorem cluster_subset_Icc {n l : ℕ} (hn : 0 < n) (hl : 1 < l) (i : ℕ)
    (τ : Dynamics.Word (Fin n)) :
    cluster n l i τ ⊆
      Set.Icc (digitWordVal l τ)
        (digitWordVal l τ + (l : ℝ)⁻¹ ^ τ.length * Metric.diam (levelUnion n l i)) := by
  intro x hx
  rw [cluster_eq_wordMap_image_levelUnion] at hx
  rcases hx with ⟨y, hy, rfl⟩
  rw [wordMap_digitIFS_eq, Set.mem_Icc]
  have hy0 : 0 ≤ y := by
    rcases mem_levelUnion_iff.mp hy with ⟨ω, _, hω⟩
    rw [basicInterval_eq_Icc] at hω
    exact (digitWordVal_nonneg l ω).trans hω.1
  have hy1 : y ≤ Metric.diam (levelUnion n l i) := by
    rw [diam_levelUnion hn hl i, ← sSup_levelUnion hn hl i]
    exact le_csSup (isCompact_levelUnion n l i).bddAbove hy
  have hpow : 0 ≤ (l : ℝ)⁻¹ ^ τ.length := by positivity
  exact ⟨by linarith [mul_nonneg hpow hy0], by nlinarith⟩

/-- Exact infimum of a cluster: $\inf \mathrm{cluster}(n, l, i, \tau) = \phi_\tau(0)$. -/
theorem sInf_cluster {n l : ℕ} (hn : 0 < n) (hl : 1 < l) (i : ℕ) (τ : Dynamics.Word (Fin n)) :
    sInf (cluster n l i τ) = digitWordVal l τ :=
  le_antisymm
    (csInf_le (isCompact_cluster n l i τ).bddBelow (left_mem_cluster hn i τ))
    (le_csInf ⟨_, left_mem_cluster hn i τ⟩ fun _ hx ↦ (cluster_subset_Icc hn hl i τ hx).1)

/-- Exact supremum of a cluster:
$\sup \mathrm{cluster}(n, l, i, \tau) = \phi_\tau(0) + l^{-|\tau|} |O_i|$. -/
theorem sSup_cluster {n l : ℕ} (hn : 0 < n) (hl : 1 < l) (i : ℕ) (τ : Dynamics.Word (Fin n)) :
    sSup (cluster n l i τ) =
      digitWordVal l τ + (l : ℝ)⁻¹ ^ τ.length * Metric.diam (levelUnion n l i) :=
  le_antisymm
    (csSup_le ⟨_, left_mem_cluster hn i τ⟩ fun _ hx ↦ (cluster_subset_Icc hn hl i τ hx).2)
    (le_csSup (isCompact_cluster n l i τ).bddAbove (right_mem_cluster hn hl i τ))

/-- Left-endpoint agreement with the first child cluster. -/
lemma sInf_cluster_append_zero {n l : ℕ} (hn : 0 < n) (hl : 1 < l) (i : ℕ)
    (τ : Dynamics.Word (Fin n)) :
    sInf (cluster n l i (τ ++ [⟨0, hn⟩])) = sInf (cluster n l (i + 1) τ) := by
  rw [sInf_cluster hn hl, sInf_cluster hn hl, digitWordVal_append, digitWordVal_cons,
    digitWordVal_nil]
  simp

private lemma digitIFS_last_sSup_levelUnion {n l : ℕ} (hn : 0 < n) (hl : 1 < l) (i : ℕ) :
    digitIFS n l ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (sSup (levelUnion n l i)) =
      sSup (levelUnion n l (i + 1)) := by
  rw [sSup_levelUnion hn hl i, sSup_levelUnion hn hl (i + 1)]
  have hfix := digitIFSMap_digitSup hn hl
  rw [digitIFSMap_apply] at hfix
  rw [digitIFS_apply, Fin.val_mk]
  have hlin : (digitSup n l + ((l : ℝ) - n) / ((l : ℝ) ^ i * ((l : ℝ) - 1)) + ↑(n - 1)) / l =
      (digitSup n l + ↑(n - 1)) / l +
        ((l : ℝ) - n) / ((l : ℝ) ^ i * ((l : ℝ) - 1)) / l := by ring
  rw [hlin, hfix, div_div]
  congr 2; rw [pow_succ']; ring

/-- Right-endpoint agreement with the last child cluster. -/
lemma sSup_cluster_append_last {n l : ℕ} (hn : 0 < n) (hl : 1 < l) (i : ℕ)
    (τ : Dynamics.Word (Fin n)) :
    sSup (cluster n l i (τ ++ [⟨n - 1, Nat.sub_lt hn zero_lt_one⟩])) =
      sSup (cluster n l (i + 1) τ) := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  change sSup (cluster n l i (τ ++ [last])) = sSup (cluster n l (i + 1) τ)
  rw [sSup_cluster hn hl, sSup_cluster hn hl,
    diam_levelUnion hn hl i, ← sSup_levelUnion hn hl i,
    diam_levelUnion hn hl (i + 1), ← sSup_levelUnion hn hl (i + 1)]
  calc digitWordVal l (τ ++ [last]) +
          (l : ℝ)⁻¹ ^ (τ ++ [last]).length * sSup (levelUnion n l i)
      = Dynamics.wordMap (digitIFS n l) (τ ++ [last]) (sSup (levelUnion n l i)) := by
          rw [wordMap_digitIFS_eq, add_comm]
    _ = Dynamics.wordMap (digitIFS n l) τ
          (digitIFS n l last (sSup (levelUnion n l i))) := by
        rw [Dynamics.wordMap_append, Dynamics.wordMap_singleton]; rfl
    _ = Dynamics.wordMap (digitIFS n l) τ (sSup (levelUnion n l (i + 1))) := by
        rw [digitIFS_last_sSup_levelUnion hn hl i]
    _ = digitWordVal l τ + (l : ℝ)⁻¹ ^ τ.length * sSup (levelUnion n l (i + 1)) := by
        rw [wordMap_digitIFS_eq, add_comm]

end Clusters

/-! ### Section 3: Level-$k$ Gaps, Lemma 3.4, Eq. , and Lemma 3.5 -/

section GapsAndDiameters

/-- The complement $[0, 1] \setminus O_k$ whose connected components are the level-$k$ gaps. -/
noncomputable def levelComplement (n l k : ℕ) : Set ℝ :=
  Set.Icc (0 : ℝ) 1 \ levelUnion n l k

lemma levelComplement_def (n l k : ℕ) :
    levelComplement n l k = Set.Icc (0 : ℝ) 1 \ levelUnion n l k := by rfl

@[simp, grind =]
lemma mem_levelComplement_iff {n l k : ℕ} {x : ℝ} :
    x ∈ levelComplement n l k ↔ x ∈ Set.Icc (0 : ℝ) 1 ∧ x ∉ levelUnion n l k := by rfl

/-- Predicate stating that $G$ is a level-$k$ gap interval, i.e., a connected component of
$[0, 1] \setminus O_k$. -/
def IsLevelGap (n l k : ℕ) (G : Set ℝ) : Prop :=
  ∃ x ∈ levelComplement n l k, G = connectedComponentIn (levelComplement n l k) x

lemma isLevelGap_def (n l k : ℕ) (G : Set ℝ) :
    IsLevelGap n l k G =
      (∃ x ∈ levelComplement n l k, G = connectedComponentIn (levelComplement n l k) x) := by rfl

@[simp, grind =]
lemma isLevelGap_iff {n l k : ℕ} {G : Set ℝ} :
    IsLevelGap n l k G ↔
      ∃ x ∈ levelComplement n l k, G = connectedComponentIn (levelComplement n l k) x := by rfl

/-- Explicit length formula for a gap of type $(i, k)$ (with `gapLength n l 0 k = 0`). -/
noncomputable def gapLength (n l i k : ℕ) : ℝ :=
  ((l : ℝ) - n) / (l : ℝ) ^ k * ∑ r ∈ Finset.range i, (l : ℝ) ^ r

lemma gapLength_def (n l i k : ℕ) :
    gapLength n l i k = ((l : ℝ) - n) / (l : ℝ) ^ k * ∑ r ∈ Finset.range i, (l : ℝ) ^ r := by rfl

@[simp, grind =]
lemma gapLength_zero (n l k : ℕ) : gapLength n l 0 k = 0 := by
  simp [gapLength_def]

/-- Strict monotonicity of `gapLength n l i k` in the gap type $i$ when $n < l$. -/
lemma gapLength_strictMono {n l : ℕ} (hl : n < l) (k : ℕ) :
    StrictMono (fun i ↦ gapLength n l i k) := by
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le n) hl
  have hfac : 0 < ((l : ℝ) - n) / (l : ℝ) ^ k :=
    div_pos (sub_pos.mpr (by exact_mod_cast hl)) (pow_pos hl_pos k)
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  rw [gapLength_def, gapLength_def, Finset.sum_range_succ]
  exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ (pow_pos hl_pos i)) hfac

/-- Identity $1 - |O_i| = \mathrm{gapLength}(n, l, i, i)$ for $n > 0$ and $l > 1$. -/
private lemma one_sub_diam_levelUnion {n l : ℕ} (hn : 0 < n) (hl : 1 < l) (i : ℕ) :
    1 - Metric.diam (levelUnion n l i) = gapLength n l i i := by
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast zero_lt_one.trans hl
  have hl1 : (l : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hl.ne')
  have hpow : (l : ℝ) ^ i ≠ 0 := (pow_pos hl_pos i).ne'
  have hgeom : (∑ r ∈ Finset.range i, (l : ℝ) ^ r) * ((l : ℝ) - 1) = (l : ℝ) ^ i - 1 :=
    geom_sum_mul (l : ℝ) i
  rw [diam_levelUnion hn hl i, digitSup_def, gapLength_def]
  field_simp [hl1, hpow]
  nlinarith [hgeom]

/-- Identity $1 - \sup O_i = \mathrm{gapLength}(n, l, i, i)$ for $n > 0$ and $l > 1$. -/
private lemma one_sub_sSup_levelUnion {n l : ℕ} (hn : 0 < n) (hl : 1 < l) (i : ℕ) :
    1 - sSup (levelUnion n l i) = gapLength n l i i := by
  rw [sSup_levelUnion hn hl i, ← diam_levelUnion hn hl i]
  exact one_sub_diam_levelUnion hn hl i

/-- Classification predicate for level-$k$ gaps of type $(i, k)$ ($1 \le i \le k$). -/
def IsGapOfType (n l i k : ℕ) (G : Set ℝ) : Prop :=
  1 ≤ i ∧ i ≤ k ∧
    ((i = k ∧ G = Set.Ioc (sSup (levelUnion n l k)) 1) ∨
      (i < k ∧ ∃ (τ : Dynamics.Word (Fin n)) (j : Fin n) (hj : (j : ℕ) + 1 < n),
        τ.length = k - i - 1 ∧
        G = Set.Ioo (sSup (cluster n l i (τ ++ [j])))
          (sInf (cluster n l i (τ ++ [⟨(j : ℕ) + 1, hj⟩])))))

lemma isGapOfType_def (n l i k : ℕ) (G : Set ℝ) :
    IsGapOfType n l i k G =
      (1 ≤ i ∧ i ≤ k ∧
        ((i = k ∧ G = Set.Ioc (sSup (levelUnion n l k)) 1) ∨
          (i < k ∧ ∃ (τ : Dynamics.Word (Fin n)) (j : Fin n) (hj : (j : ℕ) + 1 < n),
            τ.length = k - i - 1 ∧
            G = Set.Ioo (sSup (cluster n l i (τ ++ [j])))
              (sInf (cluster n l i (τ ++ [⟨(j : ℕ) + 1, hj⟩])))))) := by rfl

@[simp, grind =]
lemma isGapOfType_iff {n l i k : ℕ} {G : Set ℝ} :
    IsGapOfType n l i k G ↔
      1 ≤ i ∧ i ≤ k ∧
        ((i = k ∧ G = Set.Ioc (sSup (levelUnion n l k)) 1) ∨
          (i < k ∧ ∃ (τ : Dynamics.Word (Fin n)) (j : Fin n) (hj : (j : ℕ) + 1 < n),
            τ.length = k - i - 1 ∧
            G = Set.Ioo (sSup (cluster n l i (τ ++ [j])))
              (sInf (cluster n l i (τ ++ [⟨(j : ℕ) + 1, hj⟩]))))) := by rfl

/-- Step identity for sibling words `τ ++ [j]` and `τ ++ [j + 1]`. -/
private lemma digitWordVal_append_succ {n l : ℕ} (hl : 1 < l) (τ : Dynamics.Word (Fin n))
    (j : Fin n) (hj : (j : ℕ) + 1 < n) :
    digitWordVal l (τ ++ [⟨(j : ℕ) + 1, hj⟩]) =
      digitWordVal l (τ ++ [j]) + (l : ℝ)⁻¹ ^ (τ.length + 1) := by
  have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hl).ne'
  rw [digitWordVal_append, digitWordVal_append, digitWordVal_cons, digitWordVal_cons,
    digitWordVal_nil, zero_add, zero_add, Fin.val_mk, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp [hl0]; ring

/-- Image representation of an interior gap between sibling clusters:
`(sup C(τ j), inf C(τ (j+1))) = φ_{τ j} '' (sup O_i, 1)`. -/
private lemma Ioo_sibling_clusters_eq_image {n l : ℕ} (hn : 0 < n) (hl : 1 < l) (i : ℕ)
    (τ : Dynamics.Word (Fin n)) (j : Fin n) (hj : (j : ℕ) + 1 < n) :
    Set.Ioo (sSup (cluster n l i (τ ++ [j])))
        (sInf (cluster n l i (τ ++ [⟨(j : ℕ) + 1, hj⟩]))) =
      Dynamics.wordMap (digitIFS n l) (τ ++ [j]) '' Set.Ioo (sSup (levelUnion n l i)) 1 := by
  have hpow_pos : 0 < (l : ℝ)⁻¹ ^ (τ.length + 1) := by positivity
  have hlen : (τ ++ [j]).length = τ.length + 1 := by simp
  rw [sSup_cluster hn hl, sInf_cluster hn hl, digitWordVal_append_succ hl τ j hj,
    diam_levelUnion hn hl i, ← sSup_levelUnion hn hl i]
  ext x
  simp only [Set.mem_Ioo, Set.mem_image, wordMap_digitIFS_eq, hlen]
  constructor
  · rintro ⟨hx1, hx2⟩
    refine ⟨(x - digitWordVal l (τ ++ [j])) / (l : ℝ)⁻¹ ^ (τ.length + 1), ⟨?_, ?_⟩, ?_⟩
    · rw [lt_div_iff₀ hpow_pos]; linarith
    · rw [div_lt_one hpow_pos]; linarith
    · rw [mul_div_cancel₀ _ hpow_pos.ne']; ring
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    exact ⟨by nlinarith, by nlinarith⟩

/-- Exact separation between adjacent sibling clusters inside a common parent cluster. -/
theorem adjacent_cluster_gap_same_parent {n l i k : ℕ} (hn : 0 < n) (hl : 1 < l) (hik : i < k)
    (τ : Dynamics.Word (Fin n)) (hτ : τ.length = k - (i + 1)) (j : Fin n) (hj : (j : ℕ) + 1 < n) :
    sInf (cluster n l i (τ ++ [⟨(j : ℕ) + 1, hj⟩])) - sSup (cluster n l i (τ ++ [j])) =
      gapLength n l i k ∧
    sInf (cluster n l i (τ ++ [⟨(j : ℕ) + 1, hj⟩])) - sInf (cluster n l i (τ ++ [j])) =
      (l : ℝ) ^ i / (l : ℝ) ^ k ∧
    (1 ≤ i → IsGapOfType n l i k
      (Set.Ioo (sSup (cluster n l i (τ ++ [j])))
        (sInf (cluster n l i (τ ++ [⟨(j : ℕ) + 1, hj⟩]))))) := by
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast zero_lt_one.trans hl
  have hpow_eq : (l : ℝ)⁻¹ ^ (τ.length + 1) = (l : ℝ) ^ i / (l : ℝ) ^ k := by
    have hk_pow : (l : ℝ) ^ k = (l : ℝ) ^ (τ.length + 1) * (l : ℝ) ^ i := by
      rw [← pow_add, show τ.length + 1 + i = k by omega]
    rw [inv_pow, eq_div_iff (pow_pos hl_pos k).ne', hk_pow, ← mul_assoc,
      inv_mul_cancel₀ (pow_pos hl_pos _).ne', one_mul]
  refine ⟨?_, ?_, fun hi ↦ ?_⟩
  · rw [sInf_cluster hn hl, sSup_cluster hn hl, digitWordVal_append_succ hl τ j hj,
      List.length_append, List.length_singleton]
    have hdiff : digitWordVal l (τ ++ [j]) + (l : ℝ)⁻¹ ^ (τ.length + 1) -
        (digitWordVal l (τ ++ [j]) +
          (l : ℝ)⁻¹ ^ (τ.length + 1) * Metric.diam (levelUnion n l i)) =
        (l : ℝ)⁻¹ ^ (τ.length + 1) * (1 - Metric.diam (levelUnion n l i)) := by ring
    rw [hdiff, one_sub_diam_levelUnion hn hl i, gapLength_def, gapLength_def, hpow_eq]
    field_simp [(pow_pos hl_pos i).ne', (pow_pos hl_pos k).ne']
  · rw [sInf_cluster hn hl, sInf_cluster hn hl, digitWordVal_append_succ hl τ j hj,
      add_sub_cancel_left, hpow_eq]
  · refine isGapOfType_iff.mpr ⟨hi, hik.le, Or.inr ⟨hik, τ, j, hj, by omega, rfl⟩⟩

private lemma connectedComponentIn_eq_Ioc_of_bounds {s : Set ℝ} {a b x : ℝ}
    (hsub : Set.Ioc a b ⊆ s) (hx : x ∈ Set.Ioc a b) (ha : a ∉ s) (hmax : ∀ y ∈ s, y ≤ b) :
    connectedComponentIn s x = Set.Ioc a b := by
  refine Set.Subset.antisymm ?_
    (isPreconnected_Ioc.subset_connectedComponentIn hx hsub)
  intro y hy
  have hy_mem : y ∈ s := connectedComponentIn_subset s x hy
  refine ⟨?_, hmax y hy_mem⟩
  by_contra hle
  push Not at hle
  exact ha (connectedComponentIn_subset s x
    (isPreconnected_connectedComponentIn.Icc_subset hy
      (mem_connectedComponentIn (hsub hx)) ⟨hle, hx.1.le⟩))

private lemma connectedComponentIn_eq_Ioo_of_bounds {s : Set ℝ} {a b x : ℝ}
    (hsub : Set.Ioo a b ⊆ s) (hx : x ∈ Set.Ioo a b) (ha : a ∉ s) (hb : b ∉ s) :
    connectedComponentIn s x = Set.Ioo a b := by
  refine Set.Subset.antisymm ?_
    (isPreconnected_Ioo.subset_connectedComponentIn hx hsub)
  intro y hy
  constructor
  · by_contra hle
    push Not at hle
    exact ha (connectedComponentIn_subset s x
      (isPreconnected_connectedComponentIn.Icc_subset hy
        (mem_connectedComponentIn (hsub hx)) ⟨hle, hx.1.le⟩))
  · by_contra hge
    push Not at hge
    exact hb (connectedComponentIn_subset s x
      (isPreconnected_connectedComponentIn.Icc_subset
        (mem_connectedComponentIn (hsub hx)) hy ⟨hx.2.le, hge⟩))

private lemma cluster_subset_levelUnion {n l i k : ℕ} (hik : i ≤ k) {τ : Dynamics.Word (Fin n)}
    (hτ : τ.length = k - i) :
    cluster n l i τ ⊆ levelUnion n l k := by
  intro x hx
  rcases mem_cluster_iff.mp hx with ⟨ω, hω, hmem⟩
  refine mem_levelUnion_iff.mpr ⟨τ ++ ω, ?_, hmem⟩
  rw [List.length_append, hτ, hω]; omega

private lemma Ioo_sibling_clusters_disjoint_levelUnion {n l i k : ℕ} (hn : 0 < n) (hl1 : 1 < l)
    (hl : n ≤ l) (hik : i < k) {τ : Dynamics.Word (Fin n)} (hτ : τ.length = k - i - 1)
    (j : Fin n) (hj : (j : ℕ) + 1 < n) :
    Disjoint
      (Set.Ioo (sSup (cluster n l i (τ ++ [j])))
        (sInf (cluster n l i (τ ++ [⟨(j : ℕ) + 1, hj⟩]))))
      (levelUnion n l k) := by
  rw [Set.disjoint_left]
  intro x hx hxO
  rcases mem_levelUnion_iff.mp hxO with ⟨w, hw, hxw⟩
  let u := w.take (k - i)
  let v := w.drop (k - i)
  have hu_len : u.length = k - i := by simp [u, hw]
  have hv_len : v.length = i := by simp [v, hw]; omega
  have hw_eq : w = u ++ v := (List.take_append_drop (k - i) w).symm
  have hxu : x ∈ cluster n l i u :=
    mem_cluster_iff.mpr ⟨v, hv_len, hw_eq ▸ hxw⟩
  let u₁ := τ ++ [j]
  let u₂ := τ ++ [⟨(j : ℕ) + 1, hj⟩]
  have hu₁_len : u₁.length = k - i := by simp [u₁, hτ]; omega
  have hu₂_len : u₂.length = k - i := by simp [u₂, hτ]; omega
  have hval_succ : wordNatVal u₂ = wordNatVal u₁ + 1 := by
    simp only [u₁, u₂, wordNatVal_append, List.length_singleton, pow_one, wordNatVal_cons,
      wordNatVal_nil, List.length_nil, pow_zero, mul_one, add_zero]
    ring
  rcases le_or_gt (wordNatVal u) (wordNatVal u₁) with hle | hgt
  · rcases eq_or_lt_of_le hle with heq | hlt
    · have hu_eq : u = u₁ := wordNatVal_inj_of_length_eq (hu_len.trans hu₁_len.symm) heq
      have hle_sup : x ≤ sSup (cluster n l i u₁) :=
        le_csSup (isCompact_cluster n l i u₁).bddAbove (hu_eq ▸ hxu)
      exact not_lt.mpr hle_sup hx.1
    · have hsep := digitWordVal_add_le_of_wordNatVal_lt (zero_lt_one.trans hl1) hl
        (hu_len.trans hu₁_len.symm) hlt
      have hx_le : x ≤ digitWordVal l u + (l : ℝ)⁻¹ ^ u.length := by
        have hsub : cluster n l i u ⊆ basicInterval n l u := by
          rw [cluster_eq_wordMap_image_levelUnion, basicInterval_def]
          refine Set.image_mono ?_
          rw [← levelUnion_zero n l]; exact antitone_levelUnion hl (Nat.zero_le i)
        have hx' := hsub hxu; rw [basicInterval_eq_Icc] at hx'; exact hx'.2
      have hinf_le_sup : digitWordVal l u₁ ≤ sSup (cluster n l i u₁) :=
        le_csSup (isCompact_cluster n l i u₁).bddAbove (left_mem_cluster hn i u₁)
      linarith [hx.1]
  · have hle2 : wordNatVal u₂ ≤ wordNatVal u := by omega
    have hval_le : digitWordVal l u₂ ≤ digitWordVal l u := by
      rcases eq_or_lt_of_le hle2 with heq | hlt
      · rw [wordNatVal_inj_of_length_eq (hu₂_len.trans hu_len.symm) heq]
      · exact (digitWordVal_strictMono_wordNatVal hl1 hl (hu₂_len.trans hu_len.symm) hlt).le
    have hx_ge : digitWordVal l u ≤ x := (cluster_subset_Icc hn hl1 i u hxu).1
    rw [sInf_cluster hn hl1 i u₂] at hx
    linarith [hx.2]

/-- Every gap of type $(i, k)$ is a connected component of $[0, 1] \setminus O_k$. -/
theorem IsGapOfType.isLevelGap {n l i k : ℕ} {G : Set ℝ} (hn : 2 ≤ n) (hl : n < l)
    (hG : IsGapOfType n l i k G) : IsLevelGap n l k G := by
  have hn0 : 0 < n := by omega
  have hl1 : 1 < l := by omega
  rcases isGapOfType_iff.mp hG with ⟨hi1, hik, ⟨rfl, rfl⟩ | ⟨hilt, τ, j, hj, hτ, rfl⟩⟩
  · have hr_lt : sSup (levelUnion n l i) < 1 := by
      rw [sSup_levelUnion hn0 hl1 i, ← diam_levelUnion hn0 hl1 i]
      have h0 : Metric.diam (levelUnion n l 0) = 1 := by
        rw [levelUnion_zero, Real.diam_Icc zero_le_one, sub_zero]
      exact h0 ▸ diam_levelUnion_strictAnti hn0 hl hi1
    have hsub : Set.Ioc (sSup (levelUnion n l i)) 1 ⊆ levelComplement n l i := by
      intro x hx
      refine ⟨⟨le_trans ?_ hx.1.le, hx.2⟩, fun hxO ↦
        not_le.mpr hx.1 (le_csSup (isCompact_levelUnion n l i).bddAbove hxO)⟩
      exact le_csSup (isCompact_levelUnion n l i).bddAbove (zero_mem_levelUnion hn0 i)
    have hr_not : sSup (levelUnion n l i) ∉ levelComplement n l i := fun h ↦
      h.2 ((isCompact_levelUnion n l i).sSup_mem ⟨0, zero_mem_levelUnion hn0 i⟩)
    refine isLevelGap_iff.mpr ⟨1, hsub (Set.right_mem_Ioc.mpr hr_lt), ?_⟩
    exact (connectedComponentIn_eq_Ioc_of_bounds hsub (Set.right_mem_Ioc.mpr hr_lt) hr_not
      fun _ hy ↦ hy.1.2).symm
  · let u₁ := τ ++ [j]
    let u₂ := τ ++ [⟨(j : ℕ) + 1, hj⟩]
    have ha_lt_b : sSup (cluster n l i u₁) < sInf (cluster n l i u₂) := by
      have hsep := (adjacent_cluster_gap_same_parent hn0 hl1 hilt τ (by omega) j hj).1
      have hgap_pos : 0 < gapLength n l i k := by
        rw [← gapLength_zero n l k]; exact gapLength_strictMono hl k hi1
      linarith
    have ha_mem : sSup (cluster n l i u₁) ∈ levelUnion n l k :=
      cluster_subset_levelUnion hilt.le (by simp [u₁, hτ]; omega)
        ((isCompact_cluster n l i u₁).sSup_mem ⟨_, left_mem_cluster hn0 i u₁⟩)
    have hb_mem : sInf (cluster n l i u₂) ∈ levelUnion n l k :=
      cluster_subset_levelUnion hilt.le (by simp [u₂, hτ]; omega)
        ((isCompact_cluster n l i u₂).sInf_mem ⟨_, left_mem_cluster hn0 i u₂⟩)
    have hdisj := Ioo_sibling_clusters_disjoint_levelUnion hn0 hl1 hl.le hilt hτ j hj
    have hsub : Set.Ioo (sSup (cluster n l i u₁)) (sInf (cluster n l i u₂)) ⊆
        levelComplement n l k := by
      intro x hx
      have ha0 : 0 ≤ sSup (cluster n l i u₁) :=
        (cluster_subset_Icc_zero_one hl.le i u₁
          ((isCompact_cluster n l i u₁).sSup_mem ⟨_, left_mem_cluster hn0 i u₁⟩)).1
      have hb1 : sInf (cluster n l i u₂) ≤ 1 :=
        (cluster_subset_Icc_zero_one hl.le i u₂
          ((isCompact_cluster n l i u₂).sInf_mem ⟨_, left_mem_cluster hn0 i u₂⟩)).2
      exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, Set.disjoint_left.mp hdisj hx⟩
    let mid := (sSup (cluster n l i u₁) + sInf (cluster n l i u₂)) / 2
    have hmid : mid ∈ Set.Ioo (sSup (cluster n l i u₁)) (sInf (cluster n l i u₂)) :=
      ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    refine isLevelGap_iff.mpr ⟨mid, hsub hmid, ?_⟩
    exact (connectedComponentIn_eq_Ioo_of_bounds hsub hmid (fun h ↦ h.2 ha_mem)
      (fun h ↦ h.2 hb_mem)).symm

private lemma mem_some_gap_of_mem_levelComplement {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) :
    ∀ k : ℕ, ∀ x ∈ levelComplement n l k,
      ∃ i G, 1 ≤ i ∧ i ≤ k ∧ IsGapOfType n l i k G ∧ x ∈ G := by
  have hn0 : 0 < n := by omega
  have hl1 : 1 < l := by omega
  intro k
  induction k with
  | zero =>
    intro x hx
    rw [mem_levelComplement_iff, levelUnion_zero] at hx
    exact absurd hx.1 hx.2
  | succ k ih =>
    intro x hx
    rcases lt_or_ge (sSup (levelUnion n l (k + 1))) x with hgt | hle
    · refine ⟨k + 1, Set.Ioc (sSup (levelUnion n l (k + 1))) 1, Nat.succ_pos k, le_rfl,
        isGapOfType_iff.mpr ⟨Nat.succ_pos k, le_rfl, Or.inl ⟨rfl, rfl⟩⟩, hgt, hx.1.2⟩
    · have hx_le_div : x ≤ (n : ℝ) / l := by
        have hsub1 : levelUnion n l (k + 1) ⊆ levelUnion n l 1 :=
          antitone_levelUnion hl.le (Nat.succ_le_succ (Nat.zero_le k))
        have hsup_le : sSup (levelUnion n l (k + 1)) ≤ (n : ℝ) / l := by
          refine csSup_le ⟨0, zero_mem_levelUnion hn0 (k + 1)⟩ fun y hy ↦ ?_
          have hy1 := hsub1 hy; rw [levelUnion_one hn0] at hy1; exact hy1.2
        exact hle.trans hsup_le
      have hx1 : x ∈ levelUnion n l 1 := by
        rw [levelUnion_one hn0]; exact ⟨hx.1.1, hx_le_div⟩
      rw [levelUnion_succ_eq_iUnion, levelUnion_zero] at hx1
      rcases Set.mem_iUnion.mp hx1 with ⟨j, y, hy, rfl⟩
      have hy_not : y ∉ levelUnion n l k := fun hyk ↦
        hx.2 (by rw [levelUnion_succ_eq_iUnion]; exact Set.mem_iUnion.mpr ⟨j, y, hyk, rfl⟩)
      have hy_comp : y ∈ levelComplement n l k := ⟨hy, hy_not⟩
      obtain ⟨i, G', hi1, hik, hG', hyG'⟩ := ih y hy_comp
      rcases isGapOfType_iff.mp hG' with ⟨_, _, ⟨rfl, rfl⟩ | ⟨hilt, τ, j₀, hj₀, hτ, rfl⟩⟩
      · have hy_lt_one : y < 1 := by
          rcases eq_or_lt_of_le hy.2 with rfl | hlt
          · exfalso
            by_cases hj : (j : ℕ) + 1 < n
            · have hmem : digitIFS n l j 1 = digitIFS n l ⟨(j : ℕ) + 1, hj⟩ 0 := by
                simp only [digitIFS_apply, Nat.cast_add, Nat.cast_one]; ring
              exact hx.2 (by
                rw [levelUnion_succ_eq_iUnion]
                exact Set.mem_iUnion.mpr ⟨⟨(j : ℕ) + 1, hj⟩, 0, zero_mem_levelUnion hn0 i,
                  hmem.symm⟩)
            · have hj_eq : (j : ℕ) = n - 1 := by omega
              have hval : digitIFS n l j 1 = (n : ℝ) / l := by
                rw [digitIFS_apply, hj_eq, Nat.cast_sub hn0, Nat.cast_one]; ring
              have hs_lt : sSup (levelUnion n l (i + 1)) < (n : ℝ) / l := by
                rw [sSup_levelUnion hn0 hl1 (i + 1), ← diam_levelUnion hn0 hl1 (i + 1)]
                have h1 : Metric.diam (levelUnion n l 1) = (n : ℝ) / l := by
                  rw [levelUnion_one hn0, Real.diam_Icc (by positivity), sub_zero]
                exact h1 ▸ diam_levelUnion_strictAnti hn0 hl (Nat.succ_lt_succ hi1)
              linarith
          · exact hlt
        have hj : (j : ℕ) + 1 < n := by
          by_contra hge
          have hj_eq : j = ⟨n - 1, Nat.sub_lt hn0 zero_lt_one⟩ := by
            ext; dsimp; omega
          have hgt : sSup (levelUnion n l (i + 1)) < digitIFS n l j y := by
            rw [hj_eq, ← digitIFS_last_sSup_levelUnion hn0 hl1 i, digitIFS_apply, digitIFS_apply]
            exact div_lt_div_of_pos_right (by linarith [hyG'.1])
              (by exact_mod_cast zero_lt_one.trans hl1)
          linarith
        have hlen_nil : ([] : Dynamics.Word (Fin n)).length = i + 1 - i - 1 := by
          rw [List.length_nil]; omega
        have hG_type : IsGapOfType n l i (i + 1)
            (Set.Ioo (sSup (cluster n l i ([] ++ [j])))
              (sInf (cluster n l i ([] ++ [⟨(j : ℕ) + 1, hj⟩])))) :=
          isGapOfType_iff.mpr
            ⟨hi1, Nat.le_succ i, Or.inr ⟨Nat.lt_succ_self i, [], j, hj, hlen_nil, rfl⟩⟩
        have hmem_G : digitIFS n l j y ∈
            Set.Ioo (sSup (cluster n l i ([] ++ [j])))
              (sInf (cluster n l i ([] ++ [⟨(j : ℕ) + 1, hj⟩]))) := by
          rw [Ioo_sibling_clusters_eq_image hn0 hl1 i [] j hj, List.nil_append,
            Dynamics.wordMap_singleton]
          exact ⟨y, ⟨hyG'.1, hy_lt_one⟩, rfl⟩
        exact ⟨i, _, hi1, Nat.le_succ i, hG_type, hmem_G⟩
      · have hlen_cons : (j :: τ).length = k + 1 - i - 1 := by
          rw [List.length_cons, hτ]; omega
        have hG_type : IsGapOfType n l i (k + 1)
            (Set.Ioo (sSup (cluster n l i ((j :: τ) ++ [j₀])))
              (sInf (cluster n l i ((j :: τ) ++ [⟨(j₀ : ℕ) + 1, hj₀⟩])))) :=
          isGapOfType_iff.mpr ⟨hi1, hik.trans (Nat.le_succ k),
            Or.inr ⟨Nat.lt_succ_of_lt hilt, j :: τ, j₀, hj₀, hlen_cons, rfl⟩⟩
        have hmem_G : digitIFS n l j y ∈
            Set.Ioo (sSup (cluster n l i ((j :: τ) ++ [j₀])))
              (sInf (cluster n l i ((j :: τ) ++ [⟨(j₀ : ℕ) + 1, hj₀⟩]))) := by
          rw [Ioo_sibling_clusters_eq_image hn0 hl1 i (j :: τ) j₀ hj₀, List.cons_append,
            Dynamics.wordMap_cons, Set.image_comp]
          rw [Ioo_sibling_clusters_eq_image hn0 hl1 i τ j₀ hj₀] at hyG'
          exact Set.mem_image_of_mem _ hyG'
        exact ⟨i, _, hi1, hik.trans (Nat.le_succ k), hG_type, hmem_G⟩

/-- Every level-$k$ gap interval has type $(i, k)$ for some $1 \le i \le k$. -/
theorem exists_isGapOfType_of_isLevelGap {n l k : ℕ} {G : Set ℝ} (hn : 2 ≤ n) (hl : n < l)
    (hG : IsLevelGap n l k G) :
    ∃ i, 1 ≤ i ∧ i ≤ k ∧ IsGapOfType n l i k G := by
  rcases isLevelGap_iff.mp hG with ⟨x, hx, rfl⟩
  obtain ⟨i, G', hi1, hik, hG', hxG'⟩ := mem_some_gap_of_mem_levelComplement hn hl k x hx
  rcases isLevelGap_iff.mp (hG'.isLevelGap hn hl) with ⟨y, _, hG'_eq⟩
  have hcc_eq : connectedComponentIn (levelComplement n l k) x = G' := by
    rw [hG'_eq] at hxG' ⊢
    exact (connectedComponentIn_eq hxG').symm
  exact ⟨i, hi1, hik, hcc_eq ▸ hG'⟩

/-- Exact diameter of a gap of type $(i, k)$. -/
theorem diam_of_isGapOfType {n l i k : ℕ} {G : Set ℝ} (hn : 2 ≤ n) (hl : n < l)
    (hG : IsGapOfType n l i k G) :
    Metric.diam G = ((l : ℝ) - n) / (l : ℝ) ^ k * ∑ r ∈ Finset.range i, (l : ℝ) ^ r := by
  have hn0 : 0 < n := by omega
  have hl1 : 1 < l := by omega
  rcases isGapOfType_iff.mp hG with ⟨hi1, hik, ⟨rfl, rfl⟩ | ⟨hilt, τ, j, hj, hτ, rfl⟩⟩
  · have hr_le : sSup (levelUnion n l i) ≤ 1 := by
      have h0 : Metric.diam (levelUnion n l 0) = 1 := by
        rw [levelUnion_zero, Real.diam_Icc zero_le_one, sub_zero]
      rw [sSup_levelUnion hn0 hl1 i, ← diam_levelUnion hn0 hl1 i]
      exact (diam_levelUnion_strictAnti hn0 hl hi1).le.trans_eq h0
    rw [Real.diam_Ioc hr_le, one_sub_sSup_levelUnion hn0 hl1 i, gapLength_def]
  · have hsep := (adjacent_cluster_gap_same_parent hn0 hl1 hilt τ (by omega) j hj).1
    have hgap_nn : 0 ≤ gapLength n l i k := by
      rw [← gapLength_zero n l k]; exact (gapLength_strictMono hl k hi1).le
    rw [Real.diam_Ioo (by linarith), hsep, gapLength_def]

/-- Exact Lebesgue measure of a gap of type $(i, k)$. -/
theorem volume_of_isGapOfType {n l i k : ℕ} {G : Set ℝ} (hn : 2 ≤ n) (hl : n < l)
    (hG : IsGapOfType n l i k G) :
    volume G = ENNReal.ofReal
      (((l : ℝ) - n) / (l : ℝ) ^ k * ∑ r ∈ Finset.range i, (l : ℝ) ^ r) := by
  have hn0 : 0 < n := by omega
  have hl1 : 1 < l := by omega
  rcases isGapOfType_iff.mp hG with ⟨hi1, hik, ⟨rfl, rfl⟩ | ⟨hilt, τ, j, hj, hτ, rfl⟩⟩
  · rw [Real.volume_Ioc, one_sub_sSup_levelUnion hn0 hl1 i, gapLength_def]
  · rw [Real.volume_Ioo, (adjacent_cluster_gap_same_parent hn0 hl1 hilt τ (by omega) j hj).1,
      gapLength_def]

/-- Uniqueness of gap type $(i, k)$ for a given gap interval $G$. -/
theorem IsGapOfType.unique_type {n l i₁ i₂ k : ℕ} {G : Set ℝ} (hn : 2 ≤ n) (hl : n < l)
    (h₁ : IsGapOfType n l i₁ k G) (h₂ : IsGapOfType n l i₂ k G) : i₁ = i₂ := by
  have h1 := diam_of_isGapOfType hn hl h₁
  have h2 := diam_of_isGapOfType hn hl h₂
  have hgap : gapLength n l i₁ k = gapLength n l i₂ k := by
    rw [gapLength_def, gapLength_def, ← h1, h2]
  exact (gapLength_strictMono hl k).injective hgap

/-- Base-$n$ right-append identity for `wordOfNat`. -/
lemma wordOfNat_succ_right {n : ℕ} (hn : 0 < n) {d a : ℕ} (ha : a < n ^ (d + 1)) :
    wordOfNat n hn (d + 1) a =
      wordOfNat n hn d (a / n) ++ [⟨a % n, Nat.mod_lt a hn⟩] := by
  have hdiv : a / n < n ^ d := (Nat.div_lt_iff_lt_mul hn).mpr (by simpa [pow_succ] using ha)
  refine wordNatVal_inj_of_length_eq (by simp) ?_
  rw [wordNatVal_wordOfNat hn ha, wordNatVal_append, wordNatVal_wordOfNat hn hdiv]
  simp only [List.length_singleton, pow_one, wordNatVal_cons, wordNatVal_nil, List.length_nil,
    pow_zero, mul_one, add_zero]
  rw [mul_comm, Nat.div_add_mod a n]

/-- Dichotomy for the gap between two consecutive type-$(i, k)$ clusters indexed by $m$ and
$m + 1$: if $n \nmid (m + 1)$ they share a parent $(i + 1, k)$ cluster and have gap length
`gapLength n l i k` (and left-endpoint shift $l^i / l^k$); if $n \mid (m + 1)$ they lie in
different parent clusters and are separated by a gap of type $(j, k)$ with $i + 1 \le j < k$. -/
theorem adjacent_cluster_gap_exists_type {n l i k : ℕ} (hn : 0 < n) (hl : 1 < l) (hik : i < k)
    {m : ℕ} (hm : m + 1 < n ^ (k - i)) :
    (¬ n ∣ (m + 1) →
      sInf (cluster n l i (wordOfNat n hn (k - i) (m + 1))) -
        sSup (cluster n l i (wordOfNat n hn (k - i) m)) = gapLength n l i k ∧
      sInf (cluster n l i (wordOfNat n hn (k - i) (m + 1))) -
        sInf (cluster n l i (wordOfNat n hn (k - i) m)) = (l : ℝ) ^ i / (l : ℝ) ^ k) ∧
    (n ∣ (m + 1) →
      ∃ j, i + 1 ≤ j ∧ j < k ∧
        sInf (cluster n l i (wordOfNat n hn (k - i) (m + 1))) -
          sSup (cluster n l i (wordOfNat n hn (k - i) m)) = gapLength n l j k) := by
  suffices hgen : ∀ d : ℕ, ∀ i : ℕ, d = k - i → i < k → ∀ m : ℕ, m + 1 < n ^ d →
      (¬ n ∣ (m + 1) →
        sInf (cluster n l i (wordOfNat n hn d (m + 1))) -
          sSup (cluster n l i (wordOfNat n hn d m)) = gapLength n l i k ∧
        sInf (cluster n l i (wordOfNat n hn d (m + 1))) -
          sInf (cluster n l i (wordOfNat n hn d m)) = (l : ℝ) ^ i / (l : ℝ) ^ k) ∧
      (n ∣ (m + 1) →
        ∃ j, i + 1 ≤ j ∧ j < k ∧
          sInf (cluster n l i (wordOfNat n hn d (m + 1))) -
            sSup (cluster n l i (wordOfNat n hn d m)) = gapLength n l j k) from
    hgen (k - i) i rfl hik m hm
  intro d
  induction d with
  | zero => intro i hd hik'; omega
  | succ d ih =>
    intro i hd hik' m hm'
    have hm0 : m < n ^ (d + 1) := Nat.lt_of_succ_lt hm'
    rw [wordOfNat_succ_right hn hm', wordOfNat_succ_right hn hm0]
    constructor
    · intro hndiv
      have hmod_lt : m % n + 1 < n := by
        rcases Nat.lt_or_ge (m % n + 1) n with hlt | hge
        · exact hlt
        · exfalso
          have h1 : m % n + 1 = n := by have := Nat.mod_lt m hn; omega
          have h2 : m + 1 = n * (m / n + 1) := by
            have hdm := Nat.div_add_mod m n
            rw [Nat.mul_add, mul_one]; omega
          exact hndiv ⟨m / n + 1, h2⟩
      have hdiv_eq : (m + 1) / n = m / n := by
        have h1 : m = n * (m / n) + m % n := (Nat.div_add_mod m n).symm
        have h2 : m + 1 = n * (m / n) + (m % n + 1) := by omega
        rw [h2, Nat.mul_add_div hn, Nat.div_eq_of_lt hmod_lt, add_zero]
      have hmod_eq : (m + 1) % n = m % n + 1 := by
        have h1 : m = n * (m / n) + m % n := (Nat.div_add_mod m n).symm
        have h2 : m + 1 = n * (m / n) + (m % n + 1) := by omega
        rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt]
      have hfin : (⟨(m + 1) % n, Nat.mod_lt (m + 1) hn⟩ : Fin n) =
          ⟨(⟨m % n, Nat.mod_lt m hn⟩ : Fin n).1 + 1, hmod_lt⟩ := by
        ext; exact hmod_eq
      rw [hdiv_eq, hfin]
      have hsep := adjacent_cluster_gap_same_parent (l := l) hn hl hik'
        (wordOfNat n hn d (m / n)) (by rw [length_wordOfNat]; omega)
        ⟨m % n, Nat.mod_lt m hn⟩ hmod_lt
      exact ⟨hsep.1, hsep.2.1⟩
    · intro hdiv
      rcases hdiv with ⟨q, hq⟩
      have hq_pos : 0 < q := by
        rcases Nat.eq_zero_or_pos q with rfl | hp
        · simp at hq
        · exact hp
      have hm_eq : m = n * (q - 1) + (n - 1) := by
        have h1 : n * (q - 1) + n = n * q := by rw [← Nat.mul_succ]; congr 1; omega
        omega
      have hmod1 : (m + 1) % n = 0 := by rw [hq, Nat.mul_mod_right]
      have hmod0 : m % n = n - 1 := by
        rw [hm_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.sub_lt hn zero_lt_one)]
      have hdiv0 : m / n = q - 1 := by
        rw [hm_eq, Nat.mul_add_div hn, Nat.div_eq_of_lt (Nat.sub_lt hn zero_lt_one), add_zero]
      have hdiv_succ : (m + 1) / n = m / n + 1 := by
        rw [hq, Nat.mul_div_cancel_left q hn, hdiv0, Nat.sub_add_cancel hq_pos]
      have hq_lt : m / n + 1 < n ^ d := by
        rw [← hdiv_succ, Nat.div_lt_iff_lt_mul hn]
        simpa [pow_succ] using hm'
      have hd_pos : 0 < d := by
        by_contra hd0; push Not at hd0
        have : d = 0 := Nat.le_zero.mp hd0
        subst this; simp at hq_lt
      have hfin0 : (⟨(m + 1) % n, Nat.mod_lt (m + 1) hn⟩ : Fin n) = ⟨0, hn⟩ := by
        ext; exact hmod1
      have hfin_last : (⟨m % n, Nat.mod_lt m hn⟩ : Fin n) =
          ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
        ext; exact hmod0
      rw [hdiv_succ, hfin0, hfin_last,
        sInf_cluster_append_zero hn hl i (wordOfNat n hn d (m / n + 1)),
        sSup_cluster_append_last hn hl i (wordOfNat n hn d (m / n))]
      have hih := ih (i + 1) (by omega) (by omega) (m / n) hq_lt
      by_cases hdiv2 : n ∣ (m / n + 1)
      · obtain ⟨j, hj1, hjk, hgap⟩ := hih.2 hdiv2
        exact ⟨j, by omega, hjk, hgap⟩
      · exact ⟨i + 1, le_rfl, by omega, (hih.1 hdiv2).1⟩

/-- Algebraic identity
$n + (n - 1)\sum_{r=1}^{i-1} l^r + (l - n)(1 + \sum_{r=1}^{i-1} l^r) = l^i$ for $1 \le i$. -/
theorem cluster_gap_sum_eq_pow (n l : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    (n : ℝ) + ((n : ℝ) - 1) * ∑ r ∈ Finset.Ico 1 i, (l : ℝ) ^ r +
        ((l : ℝ) - n) * (1 + ∑ r ∈ Finset.Ico 1 i, (l : ℝ) ^ r) =
      (l : ℝ) ^ i := by
  have hsum : 1 + ∑ r ∈ Finset.Ico 1 i, (l : ℝ) ^ r = ∑ r ∈ Finset.range i, (l : ℝ) ^ r := by
    have h1 := Finset.sum_range_add_sum_Ico (fun r ↦ (l : ℝ) ^ r) hi
    simp only [Finset.sum_range_one, pow_zero] at h1
    exact h1
  have hshift : (l : ℝ) * ∑ r ∈ Finset.range i, (l : ℝ) ^ r =
      ∑ r ∈ Finset.Ico 1 i, (l : ℝ) ^ r + (l : ℝ) ^ i := by
    rw [Finset.mul_sum]
    have hmul : ∑ r ∈ Finset.range i, (l : ℝ) * (l : ℝ) ^ r =
        ∑ r ∈ Finset.Ico 1 (i + 1), (l : ℝ) ^ r := by
      have h1 := Finset.sum_Ico_add' (fun r ↦ (l : ℝ) ^ r) 0 i 1
      simp only [zero_add] at h1
      rw [← h1]
      rw [Nat.Ico_zero_eq_range]
      refine Finset.sum_congr rfl fun r _ ↦ by rw [pow_succ']
    rw [hmul, Finset.sum_Ico_succ_top hi]
  rw [← hsum] at hshift
  linear_combination hshift

/-- Exact diameter of a cluster `cluster n l i τ` for $1 \le i \le k$ and $|\tau| = k - i$. -/
theorem diam_cluster {n l i k : ℕ} (hn : 2 ≤ n) (hl : n < l) (hi : 1 ≤ i) (hik : i ≤ k)
    {τ : Dynamics.Word (Fin n)} (hτ : τ.length = k - i) :
    Metric.diam (cluster n l i τ) =
      (1 / (l : ℝ) ^ k) * ((n : ℝ) + ((n : ℝ) - 1) * ∑ r ∈ Finset.Ico 1 i, (l : ℝ) ^ r) := by
  have hn0 : 0 < n := by omega
  have hl1 : 1 < l := by omega
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast zero_lt_one.trans hl1
  have hsum : 1 + ∑ r ∈ Finset.Ico 1 i, (l : ℝ) ^ r = ∑ r ∈ Finset.range i, (l : ℝ) ^ r := by
    have h1 := Finset.sum_range_add_sum_Ico (fun r ↦ (l : ℝ) ^ r) hi
    simp only [Finset.sum_range_one, pow_zero] at h1
    exact h1
  have hOi : Metric.diam (levelUnion n l i) =
      ((n : ℝ) + ((n : ℝ) - 1) * ∑ r ∈ Finset.Ico 1 i, (l : ℝ) ^ r) / (l : ℝ) ^ i := by
    have h1 := one_sub_diam_levelUnion hn0 hl1 i
    rw [gapLength_def, ← hsum] at h1
    have h2 := cluster_gap_sum_eq_pow n l hi
    have hpow_ne : (l : ℝ) ^ i ≠ 0 := (pow_pos hl_pos i).ne'
    field_simp [hpow_ne] at h1 ⊢
    linarith
  rw [diam_cluster_eq_pow_mul_diam_levelUnion hl1 i τ, hτ, hOi, inv_pow]
  have hk_pow : (l : ℝ) ^ k = (l : ℝ) ^ (k - i) * (l : ℝ) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hik]
  rw [hk_pow]
  field_simp [(pow_pos hl_pos (k - i)).ne', (pow_pos hl_pos i).ne']

/-- Exact diameter of any cluster $U$ of type $(i, k)$ for $2 \le i \le k$. -/
theorem diam_of_isClusterOfType {n l i k : ℕ} {U : Set ℝ} (hn : 2 ≤ n) (hl : n < l)
    (hi : 2 ≤ i) (hU : IsClusterOfType n l i k U) :
    Metric.diam U =
      (1 / (l : ℝ) ^ k) * ((n : ℝ) + ((n : ℝ) - 1) * ∑ r ∈ Finset.Ico 1 i, (l : ℝ) ^ r) := by
  rcases isClusterOfType_iff.mp hU with ⟨hik, τ, hτ, rfl⟩
  exact diam_cluster hn hl (by omega) hik hτ

end GapsAndDiameters

end Papers.arxiv_2204_04725

end
