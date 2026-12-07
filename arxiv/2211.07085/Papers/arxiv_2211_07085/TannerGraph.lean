module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsiao-Wen Yu, Cheng-En Lee, Ruhui Zhang,
   Cheng-Shang Chang, Duan-Shin Lee, "Degree-degree Correlated Low-density Parity-check Codes
   Over a Binary Erasure Channel", arXiv:2211.07085 (v2), https://arxiv.org/abs/2211.07085.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ConfigurationModel.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck

import Mathlib.Tactic.FinCases

/-!
# Finite Bipartite Tanner Graphs and Binary LDPC Codes (`arXiv:2211.07085v2`)

Finite bipartite Tanner-graph representations, binary linear parity-check and generator-matrix
presentations, single-step peeling recovery over $\mathbb{F}_2$, and multi-edge-type stub-matching
constructions for Hsiao-Wen Yu, Cheng-En Lee, Ruhui Zhang, Cheng-Shang Chang, and Duan-Shin Lee,
*Degree-degree Correlated Low-density Parity-check Codes Over a Binary Erasure Channel*
(`arXiv:2211.07085v2`), formalized under standard Lean axioms.

## Main declarations

- `TannerBipartiteGraph`, `TannerBipartiteGraph.stubBalance`
- `TannerBipartiteGraph.toConfiguration`, `TannerBipartiteGraph.isBipartiteWith_toSimpleGraph`
- `TannerBipartiteGraph.parityCheckMatrix`, `TannerBipartiteGraph.ldpcCode`
- `TannerBipartiteGraph.isParityCheckMatrix_parityCheckMatrix`,
  `TannerBipartiteGraph.exists_isGeneratorMatrix`
- `TannerBipartiteGraph.mem_ldpcCode_iff`, `TannerBipartiteGraph.sub_le_finrank_ldpcCode`
- `TannerBipartiteGraph.peel_recover_of_unique`, `TannerBipartiteGraph.peelStep`,
  `TannerBipartiteGraph.peelIter`, `TannerBipartiteGraph.peelStep_peelIter_card`,
  `TannerBipartiteGraph.eq_on_compl_peelIter`, `TannerBipartiteGraph.eq_of_peelIter_eq_empty`
- `TannerBipartiteGraph.edgeDegCount`, `TannerBipartiteGraph.sum_edgeDegCount_eq_totalStubs`
- `TannerBipartiteGraph.ofEdgeCountMatrix`, `TannerBipartiteGraph.edgeDegCount_ofEdgeCountMatrix`
- `sampleTannerGraph`, `sampleTannerGraph_nonempty_nonzero_codeword`

## Source correspondence

Anchored to `arXiv2023.tex` (`arXiv:2211.07085v2`):
- Section I: Tanner bipartite graph, parity-check and generator
  matrices, vanishing $\mathbb{F}_2$ checksums, and iterative peeling recovery of erased bits.
- Section II, Section II-B, and Appendix A: finite multi-edge-type stub-matching graph construction.
-/

public section

namespace Papers.arxiv_2211_07085

open scoped BigOperators
open Finset ProbabilityTheory.ConfigurationModel

/-- A finite bipartite Tanner graph with `n` variable nodes of degrees `varDeg`, `m` check nodes
of degrees `checkDeg`, and a bijection matching variable-node stubs to check-node stubs. -/
@[ext]
structure TannerBipartiteGraph (n m : ℕ) where
  /-- Degree of each variable node `v : Fin n`. -/
  varDeg : Fin n → ℕ
  /-- Degree of each check node `c : Fin m`. -/
  checkDeg : Fin m → ℕ
  /-- Bijection connecting each variable-node stub to a unique check-node stub. -/
  matching : Stub varDeg ≃ Stub checkDeg

namespace TannerBipartiteGraph

variable {n m : ℕ}

/-- Exact stub-count balance on a finite Tanner bipartite graph: the total number of variable-node
stubs equals the total number of check-node stubs. -/
theorem stubBalance (T : TannerBipartiteGraph n m) :
    ∑ v : Fin n, T.varDeg v = ∑ c : Fin m, T.checkDeg c := by
  have h := Fintype.card_congr T.matching
  simpa [card_stub, degreeSequenceSum_def] using h

/-- Embedding of a bipartite stub matching `T : TannerBipartiteGraph n m` as a fixed-point-free
involution on the disjoint union of variable-node and check-node stubs. -/
def toConfiguration (T : TannerBipartiteGraph n m) :
    Configuration (Sum.elim T.varDeg T.checkDeg) :=
  let fwd : Stub (Sum.elim T.varDeg T.checkDeg) → Stub (Sum.elim T.varDeg T.checkDeg)
    | ⟨Sum.inl v, s⟩ => ⟨Sum.inr (T.matching ⟨v, s⟩).1, (T.matching ⟨v, s⟩).2⟩
    | ⟨Sum.inr c, s⟩ => ⟨Sum.inl (T.matching.symm ⟨c, s⟩).1, (T.matching.symm ⟨c, s⟩).2⟩
  FixedPointFreeInvolution.ofFun fwd
    (fun x ↦ by
      rcases x with ⟨v | c, s⟩
      · simp only [fwd]
        have h := T.matching.symm_apply_apply ⟨v, s⟩
        rcases h1 : T.matching ⟨v, s⟩ with ⟨c', s'⟩
        rw [h1] at h
        exact Sigma.ext (congrArg Sum.inl (congrArg Sigma.fst h))
          (by simpa using (Sigma.ext_iff.mp h).2)
      · simp only [fwd]
        have h := T.matching.apply_symm_apply ⟨c, s⟩
        rcases h1 : T.matching.symm ⟨c, s⟩ with ⟨v', s'⟩
        rw [h1] at h
        exact Sigma.ext (congrArg Sum.inr (congrArg Sigma.fst h))
          (by simpa using (Sigma.ext_iff.mp h).2))
    (fun x h ↦ by
      rcases x with ⟨v | c, s⟩
      · exact Sum.inr_ne_inl (congrArg Sigma.fst h)
      · exact Sum.inl_ne_inr (congrArg Sigma.fst h))

/-- Evaluation of `toConfiguration` on a variable-node stub `⟨Sum.inl v, s⟩`. -/
@[simp, grind =]
theorem toConfiguration_inl (T : TannerBipartiteGraph n m) (v : Fin n)
    (s : Fin (Sum.elim T.varDeg T.checkDeg (Sum.inl v))) :
    T.toConfiguration ⟨Sum.inl v, s⟩ =
      ⟨Sum.inr (T.matching ⟨v, s⟩).1, (T.matching ⟨v, s⟩).2⟩ := by
  exact FixedPointFreeInvolution.ofFun_apply _ _ _ (⟨Sum.inl v, s⟩ :
    Stub (Sum.elim T.varDeg T.checkDeg))

/-- Evaluation of `toConfiguration` on a check-node stub `⟨Sum.inr c, s⟩`. -/
@[simp, grind =]
theorem toConfiguration_inr (T : TannerBipartiteGraph n m) (c : Fin m)
    (s : Fin (Sum.elim T.varDeg T.checkDeg (Sum.inr c))) :
    T.toConfiguration ⟨Sum.inr c, s⟩ =
      ⟨Sum.inl (T.matching.symm ⟨c, s⟩).1, (T.matching.symm ⟨c, s⟩).2⟩ := by
  exact FixedPointFreeInvolution.ofFun_apply _ _ _ (⟨Sum.inr c, s⟩ :
    Stub (Sum.elim T.varDeg T.checkDeg))

/-- The underlying `SimpleGraph (Fin n ⊕ Fin m)` of a `TannerBipartiteGraph` is bipartite between
variable nodes `Set.range Sum.inl` and check nodes `Set.range Sum.inr`. -/
theorem isBipartiteWith_toSimpleGraph (T : TannerBipartiteGraph n m) :
    T.toConfiguration.toSimpleGraph.IsBipartiteWith
      (Set.range (Sum.inl : Fin n → Fin n ⊕ Fin m))
      (Set.range (Sum.inr : Fin m → Fin n ⊕ Fin m)) where
  disjoint := by
    rw [Set.disjoint_left]
    rintro _ ⟨v, rfl⟩ ⟨c, hc⟩
    exact Sum.inl_ne_inr hc.symm
  mem_of_adj := by
    intro a b hadj
    rw [Configuration.toSimpleGraph_adj] at hadj
    rcases a with v | c
    · obtain ⟨_, s, hs⟩ := hadj
      rw [toConfiguration_inl] at hs
      exact Or.inl ⟨⟨v, rfl⟩, ⟨(T.matching ⟨v, s⟩).1, hs⟩⟩
    · obtain ⟨_, s, hs⟩ := hadj
      rw [toConfiguration_inr] at hs
      exact Or.inr ⟨⟨c, rfl⟩, ⟨(T.matching.symm ⟨c, s⟩).1, hs⟩⟩

/-- Binary parity-check matrix $H \in \mathbb{F}_2^{m \times n}$ associated with a Tanner graph `T`,
whose `(c, v)` entry is the mod-`2` multiplicity of edges between check node `c` and variable
node `v`. -/
def parityCheckMatrix (T : TannerBipartiteGraph n m) : Matrix (Fin m) (Fin n) (ZMod 2) :=
  Matrix.of fun c v ↦
    ((Finset.univ.filter (fun s : Fin (T.varDeg v) ↦ (T.matching ⟨v, s⟩).1 = c)).card : ZMod 2)

/-- Definitional unfolding of `TannerBipartiteGraph.parityCheckMatrix`. -/
lemma parityCheckMatrix_def (T : TannerBipartiteGraph n m) :
    T.parityCheckMatrix = Matrix.of fun c v ↦
      ((Finset.univ.filter (fun s : Fin (T.varDeg v) ↦ (T.matching ⟨v, s⟩).1 = c)).card :
        ZMod 2) := by rfl

/-- Evaluation of `TannerBipartiteGraph.parityCheckMatrix` at check node `c` and variable node `v`.
-/
@[simp, grind =]
theorem parityCheckMatrix_apply (T : TannerBipartiteGraph n m) (c : Fin m) (v : Fin n) :
    T.parityCheckMatrix c v =
      ((Finset.univ.filter (fun s : Fin (T.varDeg v) ↦ (T.matching ⟨v, s⟩).1 = c)).card :
        ZMod 2) := by rfl

/-- The binary LDPC linear code $\mathcal{C} = \ker(H) \subseteq \mathbb{F}_2^n$ checked by the
parity-check matrix of `T`. -/
noncomputable def ldpcCode (T : TannerBipartiteGraph n m) : TauCeti.LinearCode (ZMod 2) (Fin n) :=
  T.parityCheckMatrix.checkedBy

/-- Definitional unfolding of `TannerBipartiteGraph.ldpcCode`. -/
lemma ldpcCode_def (T : TannerBipartiteGraph n m) :
    T.ldpcCode = T.parityCheckMatrix.checkedBy := by rfl

/-- `T.parityCheckMatrix` is a canonical parity-check matrix for `T.ldpcCode`. -/
theorem isParityCheckMatrix_parityCheckMatrix (T : TannerBipartiteGraph n m) :
    T.ldpcCode.IsParityCheckMatrix T.parityCheckMatrix := by
  rw [ldpcCode_def]
  exact T.parityCheckMatrix.isParityCheckMatrix_checkedBy

/-- Every Tanner-graph LDPC code admits a full-rank generator matrix $G$ satisfying $H G^\top = 0$.
-/
theorem exists_isGeneratorMatrix (T : TannerBipartiteGraph n m) :
    ∃ G : Matrix (Fin (Module.finrank (ZMod 2) T.ldpcCode)) (Fin n) (ZMod 2),
      T.ldpcCode.IsGeneratorMatrix G ∧ LinearIndependent (ZMod 2) G.row ∧
        T.parityCheckMatrix * G.transpose = 0 := by
  obtain ⟨G, hG, hli⟩ := T.ldpcCode.exists_isGeneratorMatrix
  exact ⟨G, hG, hli, hG.mul_transpose_eq_zero T.isParityCheckMatrix_parityCheckMatrix⟩

/-- A binary word `x : Fin n → ZMod 2` is a valid codeword of `T.ldpcCode` if and only if every
check node `c : Fin m` has vanishing $\mathbb{F}_2$-checksum. -/
@[simp, grind =]
theorem mem_ldpcCode_iff (T : TannerBipartiteGraph n m) (x : Fin n → ZMod 2) :
    x ∈ T.ldpcCode ↔ ∀ c : Fin m, ∑ v : Fin n, T.parityCheckMatrix c v * x v = 0 := by
  rw [ldpcCode_def, Matrix.mem_checkedBy_iff, funext_iff]
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]

/-- Dimension lower bound: the binary LDPC code checked by `m` parity checks on `n` variable nodes
has $\mathbb{F}_2$-dimension at least `n - m`. -/
theorem sub_le_finrank_ldpcCode (T : TannerBipartiteGraph n m) :
    n - m ≤ Module.finrank (ZMod 2) T.ldpcCode := by
  rw [ldpcCode_def, Matrix.finrank_checkedBy, Fintype.card_fin]
  have hr : T.parityCheckMatrix.rank ≤ m := by
    simpa [Fintype.card_fin] using T.parityCheckMatrix.rank_le_height
  omega

/-- Single-step peeling recovery over $\mathbb{F}_2$: if `x ∈ T.ldpcCode` is a valid codeword and
check node `c` has parity-check entry `1` at erased variable node `v₀` while every other erased
variable node `v ≠ v₀` has `T.parityCheckMatrix c v = 0`, then `x v₀` equals the checksum of the
non-erased variable nodes incident to `c`. -/
theorem peel_recover_of_unique (T : TannerBipartiteGraph n m) {x : Fin n → ZMod 2}
    (hx : x ∈ T.ldpcCode) {erased : Finset (Fin n)} {c : Fin m} {v₀ : Fin n}
    (hv₀_mem : v₀ ∈ erased) (hcv₀ : T.parityCheckMatrix c v₀ = 1)
    (huniq : ∀ v ∈ erased, v ≠ v₀ → T.parityCheckMatrix c v = 0) :
    x v₀ = ∑ v ∈ Finset.univ.filter (· ∉ erased), T.parityCheckMatrix c v * x v := by
  have hcheck := (T.mem_ldpcCode_iff x).mp hx c
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ erased)] at hcheck
  have herased :
      ∑ v ∈ Finset.univ.filter (· ∈ erased), T.parityCheckMatrix c v * x v = x v₀ := by
    rw [Finset.sum_eq_single v₀]
    · rw [hcv₀, one_mul]
    · intro v hv hne
      rw [huniq v (Finset.mem_filter.mp hv).2 hne, zero_mul]
    · intro hv₀_abs
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀_mem⟩) hv₀_abs
  rw [herased] at hcheck
  have hchar : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  exact hchar _ _ hcheck

/-- One round of iterative peeling on a residual erased set `erased`: removes every erased
variable node `v₀ ∈ erased` adjacent to some check node `c` whose residual mod-`2` support in
`erased` is `{v₀}`. -/
def peelStep (T : TannerBipartiteGraph n m) (erased : Finset (Fin n)) : Finset (Fin n) :=
  erased.filter fun v₀ ↦
    ∀ c : Fin m, erased.filter (fun v ↦ T.parityCheckMatrix c v ≠ 0) ≠ {v₀}

/-- Definitional unfolding of `TannerBipartiteGraph.peelStep`. -/
lemma peelStep_def (T : TannerBipartiteGraph n m) (erased : Finset (Fin n)) :
    T.peelStep erased = erased.filter fun v₀ ↦
      ∀ c : Fin m, erased.filter (fun v ↦ T.parityCheckMatrix c v ≠ 0) ≠ {v₀} := by rfl

private lemma zmod2_ne_zero_iff_eq_one (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  revert a; decide

/-- Membership characterization for `TannerBipartiteGraph.peelStep`. -/
@[simp, grind =]
theorem mem_peelStep_iff (T : TannerBipartiteGraph n m) (erased : Finset (Fin n)) (v₀ : Fin n) :
    v₀ ∈ T.peelStep erased ↔ v₀ ∈ erased ∧
      ¬ ∃ c : Fin m, T.parityCheckMatrix c v₀ = 1 ∧
        ∀ v ∈ erased, v ≠ v₀ → T.parityCheckMatrix c v = 0 := by
  rw [peelStep_def, Finset.mem_filter, not_exists]
  refine and_congr_right fun hv₀ ↦ forall_congr' fun c ↦ not_congr ?_
  constructor
  · intro hEq
    have hv₀_in : v₀ ∈ erased.filter (fun v ↦ T.parityCheckMatrix c v ≠ 0) :=
      hEq ▸ Finset.mem_singleton_self v₀
    refine ⟨(zmod2_ne_zero_iff_eq_one _).mp (Finset.mem_filter.mp hv₀_in).2, fun v hv hne ↦ ?_⟩
    by_contra hnz
    have hv_in : v ∈ ({v₀} : Finset (Fin n)) := hEq ▸ Finset.mem_filter.mpr ⟨hv, hnz⟩
    exact hne (Finset.mem_singleton.mp hv_in)
  · rintro ⟨hc1, huniq⟩
    ext v
    simp only [Finset.mem_filter, Finset.mem_singleton, zmod2_ne_zero_iff_eq_one]
    exact ⟨fun ⟨hv, h1⟩ ↦ by by_contra hne; rw [huniq v hv hne] at h1; exact zero_ne_one h1,
      fun hv ↦ hv ▸ ⟨hv₀, hc1⟩⟩

/-- Each peeling round shrinks or preserves the residual erased variable-node set. -/
theorem peelStep_subset (T : TannerBipartiteGraph n m) (erased : Finset (Fin n)) :
    T.peelStep erased ⊆ erased := by
  rw [peelStep_def]
  exact Finset.filter_subset _ erased

/-- Residual erased variable-node set after `t` rounds of iterative peeling decoding. -/
def peelIter (T : TannerBipartiteGraph n m) (erased : Finset (Fin n)) : ℕ → Finset (Fin n)
  | 0 => erased
  | t + 1 => T.peelStep (T.peelIter erased t)

@[simp, grind =]
theorem peelIter_zero (T : TannerBipartiteGraph n m) (erased : Finset (Fin n)) :
    T.peelIter erased 0 = erased := by rfl

@[simp, grind =]
theorem peelIter_succ (T : TannerBipartiteGraph n m) (erased : Finset (Fin n)) (t : ℕ) :
    T.peelIter erased (t + 1) = T.peelStep (T.peelIter erased t) := by rfl

/-- The residual erased set `T.peelIter erased t` shrinks monotonically with `t`. -/
theorem peelIter_subset_succ (T : TannerBipartiteGraph n m) (erased : Finset (Fin n)) (t : ℕ) :
    T.peelIter erased (t + 1) ⊆ T.peelIter erased t :=
  T.peelStep_subset _

private lemma peelIter_fixed_or_card_le (T : TannerBipartiteGraph n m) (erased : Finset (Fin n)) :
    ∀ t : ℕ, T.peelStep (T.peelIter erased t) = T.peelIter erased t ∨
      (T.peelIter erased t).card + t ≤ erased.card
  | 0 => Or.inr (Nat.add_zero _).le
  | t + 1 => by
      rcases T.peelIter_fixed_or_card_le erased t with hfix | hcard
      · left
        rw [peelIter_succ, hfix, hfix]
      · by_cases hEq : T.peelStep (T.peelIter erased t) = T.peelIter erased t
        · left
          rw [peelIter_succ, hEq, hEq]
        · right
          have hlt : (T.peelStep (T.peelIter erased t)).card < (T.peelIter erased t).card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨T.peelStep_subset _, hEq⟩)
          rw [peelIter_succ]
          omega

/-- Iterative peeling terminates in at most `erased.card` rounds: no further variable nodes can be
decoded after round `erased.card`. -/
theorem peelStep_peelIter_card (T : TannerBipartiteGraph n m) (erased : Finset (Fin n)) :
    T.peelStep (T.peelIter erased erased.card) = T.peelIter erased erased.card := by
  rcases T.peelIter_fixed_or_card_le erased erased.card with hfix | hcard
  · exact hfix
  · have hzero : (T.peelIter erased erased.card).card = 0 := by omega
    have hemp : T.peelIter erased erased.card = ∅ := Finset.card_eq_zero.mp hzero
    simp [hemp, peelStep_def]

/-- Soundness of multi-round iterative peeling over $\mathbb{F}_2$: any two valid codewords
`x, y ∈ T.ldpcCode` that agree outside `erased` agree on every variable node decoded within `t`
rounds of peeling (`v₀ ∉ T.peelIter erased t`). -/
theorem eq_on_compl_peelIter (T : TannerBipartiteGraph n m) {x y : Fin n → ZMod 2}
    (hx : x ∈ T.ldpcCode) (hy : y ∈ T.ldpcCode) {erased : Finset (Fin n)}
    (hagree : ∀ v, v ∉ erased → x v = y v) :
    ∀ (t : ℕ) (v₀ : Fin n), v₀ ∉ T.peelIter erased t → x v₀ = y v₀
  | 0, v₀, hv₀ => hagree v₀ hv₀
  | t + 1, v₀, hv₀ => by
      have ih := T.eq_on_compl_peelIter hx hy hagree t
      rw [peelIter_succ, mem_peelStep_iff, not_and_or, not_not] at hv₀
      rcases hv₀ with hv₀_not | ⟨c, hc1, huniq⟩
      · exact ih v₀ hv₀_not
      · by_cases hv₀_mem : v₀ ∈ T.peelIter erased t
        · rw [T.peel_recover_of_unique hx hv₀_mem hc1 huniq,
            T.peel_recover_of_unique hy hv₀_mem hc1 huniq]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          rw [ih v (Finset.mem_filter.mp hv).2]
        · exact ih v₀ hv₀_mem

/-- Complete codeword recovery: if iterative peeling empties the residual erased set at round `t`,
every valid codeword `x ∈ T.ldpcCode` is uniquely determined by its non-erased coordinates. -/
theorem eq_of_peelIter_eq_empty (T : TannerBipartiteGraph n m) {x y : Fin n → ZMod 2}
    (hx : x ∈ T.ldpcCode) (hy : y ∈ T.ldpcCode) {erased : Finset (Fin n)}
    (hagree : ∀ v, v ∉ erased → x v = y v) {t : ℕ}
    (hempty : T.peelIter erased t = ∅) : x = y := by
  funext v
  exact T.eq_on_compl_peelIter hx hy hagree t v (by simp [hempty])

/-- Number of edges in `T` whose variable endpoint has degree `x` and whose check endpoint has
degree `y`. -/
def edgeDegCount (T : TannerBipartiteGraph n m) (x y : ℕ) : ℕ :=
  (Finset.univ.filter (fun s : Stub T.varDeg ↦
    T.varDeg s.1 = x ∧ T.checkDeg (T.matching s).1 = y)).card

/-- Definitional unfolding of `TannerBipartiteGraph.edgeDegCount`. -/
lemma edgeDegCount_def (T : TannerBipartiteGraph n m) :
    T.edgeDegCount = fun x y ↦
      (Finset.univ.filter (fun s : Stub T.varDeg ↦
        T.varDeg s.1 = x ∧ T.checkDeg (T.matching s).1 = y)).card := by rfl

/-- Evaluation of `TannerBipartiteGraph.edgeDegCount` at degree pair `(x, y)`. -/
@[simp, grind =]
theorem edgeDegCount_apply (T : TannerBipartiteGraph n m) (x y : ℕ) :
    T.edgeDegCount x y =
      (Finset.univ.filter (fun s : Stub T.varDeg ↦
        T.varDeg s.1 = x ∧ T.checkDeg (T.matching s).1 = y)).card := by rfl

/-- Summing `edgeDegCount T x y` over all `(x, y)` in any bounding product `SX ×ˢ SY` recovers the
total stub count $\sum_{v} d_v$. -/
theorem sum_edgeDegCount_eq_totalStubs (T : TannerBipartiteGraph n m)
    {SX SY : Finset ℕ}
    (hSX : ∀ v : Fin n, T.varDeg v ∈ SX)
    (hSY : ∀ c : Fin m, T.checkDeg c ∈ SY) :
    ∑ x ∈ SX, ∑ y ∈ SY, T.edgeDegCount x y = ∑ v : Fin n, T.varDeg v := by
  classical
  simp_rw [edgeDegCount_apply, ← Finset.sum_product']
  have hpart : (SX ×ˢ SY).biUnion (fun p : ℕ × ℕ ↦
      Finset.univ.filter (fun s : Stub T.varDeg ↦
        T.varDeg s.1 = p.1 ∧ T.checkDeg (T.matching s).1 = p.2)) =
      (Finset.univ : Finset (Stub T.varDeg)) := by
    ext s
    simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦
      ⟨(T.varDeg s.1, T.checkDeg (T.matching s).1), ⟨hSX s.1, hSY (T.matching s).1⟩, rfl, rfl⟩⟩
  have hdisj : Set.PairwiseDisjoint (SX ×ˢ SY : Finset (ℕ × ℕ)) (fun p : ℕ × ℕ ↦
      Finset.univ.filter (fun s : Stub T.varDeg ↦
        T.varDeg s.1 = p.1 ∧ T.checkDeg (T.matching s).1 = p.2)) := by
    intro p₁ _ p₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro s hs₁ hs₂
    have hp₁ := (Finset.mem_filter.mp hs₁).2
    have hp₂ := (Finset.mem_filter.mp hs₂).2
    exact hne (Prod.ext (hp₁.1.symm.trans hp₂.1) (hp₁.2.symm.trans hp₂.2))
  rw [← Finset.card_biUnion hdisj, hpart, Finset.card_univ, card_stub, degreeSequenceSum_def]

private noncomputable def sigmaNodeEquiv {k : ℕ} (c : Fin k → ℕ) :
    Fin (∑ a : Fin k, c a) ≃ Σ a : Fin k, Fin (c a) :=
  Fintype.equivOfCardEq (by simp)

private noncomputable def varClassStubEquiv {kv kc : ℕ} (varClassDeg varClassCount : Fin kv → ℕ)
    (edgeCounts : Fin kv → Fin kc → ℕ)
    (hVarStubs : ∀ a : Fin kv, ∑ b : Fin kc, edgeCounts a b = varClassCount a * varClassDeg a) :
    Stub (fun v : Fin (∑ a : Fin kv, varClassCount a) ↦
      varClassDeg (sigmaNodeEquiv varClassCount v).1) ≃
      (Σ a : Fin kv, Σ b : Fin kc, Fin (edgeCounts a b)) :=
  let eAssoc : (Σ p : (Σ a : Fin kv, Fin (varClassCount a)), Fin (varClassDeg p.1)) ≃
      (Σ a : Fin kv, Fin (varClassCount a) × Fin (varClassDeg a)) :=
    { toFun := fun ⟨⟨a, u⟩, t⟩ ↦ ⟨a, (u, t)⟩
      invFun := fun ⟨a, u, t⟩ ↦ ⟨⟨a, u⟩, t⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  let eBlock : ∀ a : Fin kv,
      (Fin (varClassCount a) × Fin (varClassDeg a)) ≃ Σ b : Fin kc, Fin (edgeCounts a b) :=
    fun a ↦ Fintype.equivOfCardEq (by simp [hVarStubs a])
  (Equiv.sigmaCongrLeft (sigmaNodeEquiv varClassCount)).trans <|
    eAssoc.trans (Equiv.sigmaCongrRight eBlock)

@[simp]
private lemma varClassStubEquiv_fst {kv kc : ℕ} {varClassDeg varClassCount : Fin kv → ℕ}
    {edgeCounts : Fin kv → Fin kc → ℕ}
    {hVarStubs : ∀ a : Fin kv, ∑ b : Fin kc, edgeCounts a b = varClassCount a * varClassDeg a}
    (s : Stub (fun v : Fin (∑ a : Fin kv, varClassCount a) ↦
      varClassDeg (sigmaNodeEquiv varClassCount v).1)) :
    (sigmaNodeEquiv varClassCount s.1).1 =
      (varClassStubEquiv varClassDeg varClassCount edgeCounts hVarStubs s).1 :=
  rfl

/-- Construct a finite `TannerBipartiteGraph` from variable-node degree classes `(varClassDeg,
varClassCount)`, check-node degree classes `(checkClassDeg, checkClassCount)`, an integer edge-type
multiplicity matrix `edgeCounts` satisfying stub-count conservation in each class, and an arbitrary
family of per-edge-type stub bijections `typePerm a b : Equiv.Perm (Fin (edgeCounts a b))`. -/
noncomputable def ofEdgeCountMatrix {kv kc : ℕ}
    (varClassDeg varClassCount : Fin kv → ℕ)
    (checkClassDeg checkClassCount : Fin kc → ℕ)
    (edgeCounts : Fin kv → Fin kc → ℕ)
    (hVarStubs : ∀ a : Fin kv, ∑ b : Fin kc, edgeCounts a b = varClassCount a * varClassDeg a)
    (hCheckStubs :
      ∀ b : Fin kc, ∑ a : Fin kv, edgeCounts a b = checkClassCount b * checkClassDeg b)
    (typePerm : ∀ a b, Equiv.Perm (Fin (edgeCounts a b))) :
    TannerBipartiteGraph (∑ a : Fin kv, varClassCount a) (∑ b : Fin kc, checkClassCount b) where
  varDeg := fun v ↦ varClassDeg (sigmaNodeEquiv varClassCount v).1
  checkDeg := fun c ↦ checkClassDeg (sigmaNodeEquiv checkClassCount c).1
  matching :=
    let ePermSwap : (Σ a : Fin kv, Σ b : Fin kc, Fin (edgeCounts a b)) ≃
        (Σ b : Fin kc, Σ a : Fin kv, Fin (edgeCounts a b)) :=
      { toFun := fun ⟨a, b, k⟩ ↦ ⟨b, a, typePerm a b k⟩
        invFun := fun ⟨b, a, k⟩ ↦ ⟨a, b, (typePerm a b).symm k⟩
        left_inv := fun ⟨a, b, k⟩ ↦ by simp
        right_inv := fun ⟨b, a, k⟩ ↦ by simp }
    (varClassStubEquiv varClassDeg varClassCount edgeCounts hVarStubs).trans <|
      ePermSwap.trans
        (varClassStubEquiv checkClassDeg checkClassCount (fun b a ↦ edgeCounts a b)
          hCheckStubs).symm

/-- Exact edge-endpoint degree multiplicity count on `ofEdgeCountMatrix`: for every choice of
per-edge-type stub matchings `typePerm`, the number of edges with variable degree `x` and check
degree `y` equals the sum of `edgeCounts a b` over matching degree classes. -/
theorem edgeDegCount_ofEdgeCountMatrix {kv kc : ℕ}
    (varClassDeg varClassCount : Fin kv → ℕ)
    (checkClassDeg checkClassCount : Fin kc → ℕ)
    (edgeCounts : Fin kv → Fin kc → ℕ)
    (hVarStubs : ∀ a : Fin kv, ∑ b : Fin kc, edgeCounts a b = varClassCount a * varClassDeg a)
    (hCheckStubs :
      ∀ b : Fin kc, ∑ a : Fin kv, edgeCounts a b = checkClassCount b * checkClassDeg b)
    (typePerm : ∀ a b, Equiv.Perm (Fin (edgeCounts a b)))
    (x y : ℕ) :
    (ofEdgeCountMatrix varClassDeg varClassCount checkClassDeg checkClassCount
      edgeCounts hVarStubs hCheckStubs typePerm).edgeDegCount x y =
      ∑ a : Fin kv, ∑ b : Fin kc,
        if varClassDeg a = x ∧ checkClassDeg b = y then edgeCounts a b else 0 := by
  classical
  let eV := varClassStubEquiv varClassDeg varClassCount edgeCounts hVarStubs
  let eC := varClassStubEquiv checkClassDeg checkClassCount (fun b a ↦ edgeCounts a b) hCheckStubs
  let T := ofEdgeCountMatrix varClassDeg varClassCount checkClassDeg checkClassCount
    edgeCounts hVarStubs hCheckStubs typePerm
  rw [edgeDegCount_apply]
  have hcard :
      (Finset.univ.filter (fun s : Stub T.varDeg ↦
          T.varDeg s.1 = x ∧ T.checkDeg (T.matching s).1 = y)).card =
      (Finset.univ.filter (fun p : (Σ a : Fin kv, Σ b : Fin kc, Fin (edgeCounts a b)) ↦
          varClassDeg p.1 = x ∧ checkClassDeg p.2.1 = y)).card := by
    refine Finset.card_bij (fun s _ ↦ eV s) ?_ ?_ ?_
    · intro s hs
      have hs' := (Finset.mem_filter.mp hs).2
      have hv : T.varDeg s.1 = varClassDeg (eV s).1 := rfl
      have hc : T.checkDeg (T.matching s).1 = checkClassDeg (eV s).2.1 := by
        change checkClassDeg (sigmaNodeEquiv checkClassCount
          (eC.symm ⟨(eV s).2.1, (eV s).1, typePerm (eV s).1 (eV s).2.1 (eV s).2.2⟩).1).1 =
            checkClassDeg (eV s).2.1
        rw [varClassStubEquiv_fst (hVarStubs := hCheckStubs), eC.apply_symm_apply]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv ▸ hs'.1, hc ▸ hs'.2⟩
    · intro s₁ _ s₂ _ h
      exact eV.injective h
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      have hv : T.varDeg (eV.symm p).1 = varClassDeg p.1 := by
        change varClassDeg (sigmaNodeEquiv varClassCount (eV.symm p).1).1 = varClassDeg p.1
        rw [varClassStubEquiv_fst (hVarStubs := hVarStubs), eV.apply_symm_apply]
      have hc : T.checkDeg (T.matching (eV.symm p)).1 = checkClassDeg p.2.1 := by
        change checkClassDeg (sigmaNodeEquiv checkClassCount
          (eC.symm ⟨(eV (eV.symm p)).2.1, (eV (eV.symm p)).1,
            typePerm (eV (eV.symm p)).1 (eV (eV.symm p)).2.1 (eV (eV.symm p)).2.2⟩).1).1 =
              checkClassDeg p.2.1
        rw [varClassStubEquiv_fst (hVarStubs := hCheckStubs), eC.apply_symm_apply,
          eV.apply_symm_apply]
      exact ⟨eV.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.symm ▸ hp'.1, hc.symm ▸ hp'.2⟩,
        eV.apply_symm_apply p⟩
  rw [hcard, ← Fintype.card_subtype]
  have eSub :
      {p : (Σ a : Fin kv, Σ b : Fin kc, Fin (edgeCounts a b)) //
        varClassDeg p.1 = x ∧ checkClassDeg p.2.1 = y} ≃
      (Σ a : Fin kv, Σ b : Fin kc,
        { _k : Fin (edgeCounts a b) // varClassDeg a = x ∧ checkClassDeg b = y }) :=
    { toFun := fun ⟨⟨a, b, k⟩, h⟩ ↦ ⟨a, b, ⟨k, h⟩⟩
      invFun := fun ⟨a, b, ⟨k, h⟩⟩ ↦ ⟨⟨a, b, k⟩, h⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, ⟨_, _⟩⟩ ↦ rfl }
  rw [Fintype.card_congr eSub]
  simp only [Fintype.card_sigma]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs with h <;> simp [h]

end TannerBipartiteGraph

/-- Concrete `(6, 2)` binary Tanner graph with 2 degree-`2` variable nodes, 4 degree-`1` variable
nodes, and 2 degree-`4` check nodes (`8` total stubs on each side). -/
def sampleTannerGraph : TannerBipartiteGraph 6 2 where
  varDeg := fun v ↦ if v.val < 2 then 2 else 1
  checkDeg := fun _ ↦ 4
  matching :=
    { toFun := fun ⟨v, s⟩ ↦
        match v.val, s.val with
        | 0, 0 => ⟨0, 0⟩
        | 0, 1 => ⟨1, 0⟩
        | 1, 0 => ⟨0, 1⟩
        | 1, 1 => ⟨1, 1⟩
        | 2, 0 => ⟨0, 2⟩
        | 3, 0 => ⟨0, 3⟩
        | 4, 0 => ⟨1, 2⟩
        | _, _ => ⟨1, 3⟩
      invFun := fun ⟨c, s⟩ ↦
        match c.val, s.val with
        | 0, 0 => ⟨0, 0⟩
        | 0, 1 => ⟨1, 0⟩
        | 0, 2 => ⟨2, 0⟩
        | 0, 3 => ⟨3, 0⟩
        | 1, 0 => ⟨0, 1⟩
        | 1, 1 => ⟨1, 1⟩
        | 1, 2 => ⟨4, 0⟩
        | _, _ => ⟨5, 0⟩
      left_inv := fun ⟨v, s⟩ ↦ by fin_cases v <;> fin_cases s <;> rfl
      right_inv := fun ⟨c, s⟩ ↦ by fin_cases c <;> fin_cases s <;> rfl }

/-- Verification that `sampleTannerGraph` admits a non-zero codeword `(0, 0, 1, 1, 0, 0)` in its
`TauCeti.LinearCode` over `ZMod 2` and has dimension at least `4`. -/
theorem sampleTannerGraph_nonempty_nonzero_codeword :
    ∃ x ∈ sampleTannerGraph.ldpcCode,
      x ≠ 0 ∧ 4 ≤ Module.finrank (ZMod 2) sampleTannerGraph.ldpcCode := by
  let x : Fin 6 → ZMod 2 := fun v ↦ if v.val = 2 ∨ v.val = 3 then 1 else 0
  refine ⟨x, ?_, ?_, sampleTannerGraph.sub_le_finrank_ldpcCode⟩
  · rw [sampleTannerGraph.mem_ldpcCode_iff]
    intro c
    fin_cases c <;> decide
  · intro hx
    have h2 : x 2 = 0 := congrFun hx 2
    revert h2
    decide

end Papers.arxiv_2211_07085

end
