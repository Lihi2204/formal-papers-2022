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
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Probability.Density

/-!
# Off-Diagonal Walk Sparsity, Greedy Basis Pursuit, and Mutual-Information Spanning

Graph-matrix support, greedy basis pursuit, and mutual-information spanning foundations for
*Provably Private Distributed Averaging Consensus: An Information-Theoretic Approach*, proved
under standard Lean axioms:

1. **Off-diagonal support and walk positivity**: off-diagonal support equivalence
   `SameOffDiagSupport` ($A \sim B$), entrywise nonnegativity of matrix powers, extended and
   finite graph-distance vanishing bounds for $W^t$, and strict positivity at `G.dist i j`.
2. **Greedy basis pursuit**: finite index prefixes `basisPursuitPrefix`, full selected index set
   `basisPursuitIdxSet`, basis-pursuit vector set `basisPursuit`, linear independence and prefix
   spanning in arbitrary real modules, and finite-dimensional cardinality, ordered index
   embedding `basisPursuitOrderEmb`, and prefix-span guarantees `basisPursuit_lemma` and
   `basisPursuit_lemma_fin`.
3. **Mutual-information density integral and linear-span invariance**: Radon–Nikodym joint and
   marginal PDF integral formula `toReal_mutualInfoRV_eq_integral_pdf_mul_log` and countable/finite
   row-span invariance `mutualInfoRV_pi_dotProduct_eq_of_span_eq` and
   `mutualInfoRV_dotProduct_eq_of_mem_span`.

## Main declarations

* `Papers.arxiv_2202_09398.SameOffDiagSupport`,
  `Papers.arxiv_2202_09398.sameOffDiagSupport_def`,
  `Papers.arxiv_2202_09398.sameOffDiagSupport_iff`,
  `Papers.arxiv_2202_09398.SameOffDiagSupport.refl`,
  `Papers.arxiv_2202_09398.SameOffDiagSupport.symm`,
  `Papers.arxiv_2202_09398.SameOffDiagSupport.trans`,
  `Papers.arxiv_2202_09398.sameOffDiagSupport_adjMatrix_iff`,
  `Papers.arxiv_2202_09398.pow_apply_nonneg_of_nonneg`,
  `Papers.arxiv_2202_09398.edist_le_of_pow_apply_ne_zero`,
  `Papers.arxiv_2202_09398.pow_apply_eq_zero_of_lt_edist`,
  `Papers.arxiv_2202_09398.pow_apply_eq_zero_of_lt_dist`,
  `Papers.arxiv_2202_09398.pow_dist_apply_pos_of_reachable`.
* `Papers.arxiv_2202_09398.basisPursuitPrefix`,
  `Papers.arxiv_2202_09398.basisPursuitPrefix_zero`,
  `Papers.arxiv_2202_09398.basisPursuitPrefix_succ_of_mem`,
  `Papers.arxiv_2202_09398.basisPursuitPrefix_succ_of_notMem`,
  `Papers.arxiv_2202_09398.basisPursuitPrefix_one_of_ne_zero`,
  `Papers.arxiv_2202_09398.basisPursuitPrefix_mono`,
  `Papers.arxiv_2202_09398.lt_of_mem_basisPursuitPrefix`,
  `Papers.arxiv_2202_09398.basisPursuitIdxSet`,
  `Papers.arxiv_2202_09398.basisPursuitIdxSet_def`,
  `Papers.arxiv_2202_09398.mem_basisPursuitIdxSet_iff`,
  `Papers.arxiv_2202_09398.mem_basisPursuitPrefix_iff_mem_idxSet_and_lt`,
  `Papers.arxiv_2202_09398.mem_basisPursuitIdxSet_iff_notMem_span`,
  `Papers.arxiv_2202_09398.basisPursuit`, `Papers.arxiv_2202_09398.basisPursuit_def`,
  `Papers.arxiv_2202_09398.mem_basisPursuit_iff`,
  `Papers.arxiv_2202_09398.linearIndependent_basisPursuitIdxSet`,
  `Papers.arxiv_2202_09398.injOn_basisPursuitIdxSet`,
  `Papers.arxiv_2202_09398.linearIndependent_basisPursuit`,
  `Papers.arxiv_2202_09398.mem_span_basisPursuit_of_le`,
  `Papers.arxiv_2202_09398.mem_span_basisPursuit`,
  `Papers.arxiv_2202_09398.finite_basisPursuitIdxSet`,
  `Papers.arxiv_2202_09398.finite_basisPursuit`,
  `Papers.arxiv_2202_09398.ncard_basisPursuit_le_finrank`,
  `Papers.arxiv_2202_09398.basisPursuitIdxFinset`,
  `Papers.arxiv_2202_09398.basisPursuitIdxFinset_def`,
  `Papers.arxiv_2202_09398.mem_basisPursuitIdxFinset`,
  `Papers.arxiv_2202_09398.basisPursuitOrderEmb`,
  `Papers.arxiv_2202_09398.basisPursuitOrderEmb_def`,
  `Papers.arxiv_2202_09398.basisPursuit_lemma`,
  `Papers.arxiv_2202_09398.basisPursuit_lemma_fin`.
* `Papers.arxiv_2202_09398.toReal_mutualInfoRV_eq_integral_pdf_mul_log`,
  `Papers.arxiv_2202_09398.mutualInfoRV_pi_dotProduct_eq_of_span_eq`,
  `Papers.arxiv_2202_09398.mutualInfoRV_dotProduct_eq_of_mem_span`.

## Source correspondence

* `arXiv:2202.09398`, Section 2 (,
  `arxiv.tex:181–203`): `SameOffDiagSupport`,
  `basisPursuitPrefix`, `basisPursuitIdxSet`, `basisPursuit`, and
  `toReal_mutualInfoRV_eq_integral_pdf_mul_log` (`\eqref{mut}`).
* `arXiv:2202.09398`, Appendix B.2, Lemma B.1 (,
  `appendix.tex:89–97`): `basisPursuit_lemma`,
  `basisPursuit_lemma_fin`.
* `arXiv:2202.09398`, Appendix B.2, Lemma B.2 (,
  `appendix.tex:100–121`):
  `mutualInfoRV_dotProduct_eq_of_mem_span`, `mutualInfoRV_pi_dotProduct_eq_of_span_eq`.
* `arXiv:2202.09398`, Appendix B.4, `\eqref{a17}`
  (`appendix.tex:183–192`): `pow_apply_nonneg_of_nonneg`,
  `edist_le_of_pow_apply_ne_zero`, `pow_apply_eq_zero_of_lt_edist`,
  `pow_apply_eq_zero_of_lt_dist`, `pow_dist_apply_pos_of_reachable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_09398

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

/-! ### 1. Off-Diagonal Matrix Support and Graph Walk Positivity -/

section OffDiagSupport
variable {V R S T : Type*}

/-- Two square matrices `A` and `B` have the **same off-diagonal support** ($A \sim B$) when for
all distinct indices `i ≠ j`, `A i j = 0 ↔ B i j = 0`. -/
def SameOffDiagSupport [Zero R] [Zero S] (A : Matrix V V R) (B : Matrix V V S) : Prop :=
  ∀ i j, i ≠ j → (A i j = 0 ↔ B i j = 0)

/-- Definitional unfolding of `SameOffDiagSupport`. -/
theorem sameOffDiagSupport_def [Zero R] [Zero S] (A : Matrix V V R) (B : Matrix V V S) :
    SameOffDiagSupport A B ↔ ∀ i j, i ≠ j → (A i j = 0 ↔ B i j = 0) := by
  rfl

/-- Pointwise characterization of `SameOffDiagSupport`. -/
@[simp, grind =] theorem sameOffDiagSupport_iff [Zero R] [Zero S] {A : Matrix V V R}
    {B : Matrix V V S} : SameOffDiagSupport A B ↔ ∀ i j, i ≠ j → (A i j = 0 ↔ B i j = 0) := by
  rfl

/-- `SameOffDiagSupport` is reflexive. -/
theorem SameOffDiagSupport.refl [Zero R] (A : Matrix V V R) : SameOffDiagSupport A A := by
  exact fun _ _ _ ↦ Iff.rfl

/-- `SameOffDiagSupport` is symmetric. -/
theorem SameOffDiagSupport.symm [Zero R] [Zero S] {A : Matrix V V R} {B : Matrix V V S}
    (h : SameOffDiagSupport A B) : SameOffDiagSupport B A := by
  exact fun i j hij ↦ (h i j hij).symm

/-- `SameOffDiagSupport` is transitive. -/
theorem SameOffDiagSupport.trans [Zero R] [Zero S] [Zero T] {A : Matrix V V R}
    {B : Matrix V V S} {C : Matrix V V T} (hAB : SameOffDiagSupport A B)
    (hBC : SameOffDiagSupport B C) : SameOffDiagSupport A C := by
  exact fun i j hij ↦ (hAB i j hij).trans (hBC i j hij)

/-- A real matrix `W` has the same off-diagonal support as `G.adjMatrix ℝ` iff for all `i ≠ j`,
`W i j = 0 ↔ ¬ G.Adj i j`. -/
theorem sameOffDiagSupport_adjMatrix_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Matrix V V ℝ) :
    SameOffDiagSupport W (G.adjMatrix ℝ) ↔ ∀ i j, i ≠ j → (W i j = 0 ↔ ¬ G.Adj i j) := by
  exact forall₃_congr fun i j _ ↦ by simp [SimpleGraph.adjMatrix_apply]

end OffDiagSupport

section WalkPositivity
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every power of an entrywise nonnegative real matrix has nonnegative entries. -/
theorem pow_apply_nonneg_of_nonneg {W : Matrix V V ℝ} (hW_nonneg : ∀ i j, 0 ≤ W i j) :
    ∀ (t : ℕ) (i j : V), 0 ≤ (W ^ t) i j
  | 0, i, j => by by_cases hij : i = j <;> simp [hij]
  | t + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (pow_apply_nonneg_of_nonneg hW_nonneg t i k) (hW_nonneg k j)

/-- If `W` shares off-diagonal support with `G.adjMatrix ℝ` and `(W ^ t) i j ≠ 0`, then the
extended graph distance `G.edist i j` is at most `t`. -/
theorem edist_le_of_pow_apply_ne_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    {W : Matrix V V ℝ} (hW_supp : SameOffDiagSupport W (G.adjMatrix ℝ)) :
    ∀ {t : ℕ} {i j : V}, (W ^ t) i j ≠ 0 → G.edist i j ≤ t
  | 0, i, j, hij => by
    by_contra hne
    have hij' : i ≠ j := by rintro rfl; simp at hne
    simp [Matrix.one_apply_ne hij'] at hij
  | t + 1, i, j, hij => by
    rw [pow_succ, Matrix.mul_apply] at hij
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
    obtain ⟨hik, hkj⟩ := mul_ne_zero_iff.mp hk
    have hed_ik : G.edist i k ≤ t := edist_le_of_pow_apply_ne_zero G hW_supp hik
    by_cases hkj_eq : k = j
    · subst hkj_eq; exact hed_ik.trans (by norm_cast; omega)
    · have hadj : G.Adj k j := by
        by_contra hnadj
        exact hkj (((sameOffDiagSupport_adjMatrix_iff G W).mp hW_supp k j hkj_eq).mpr hnadj)
      calc G.edist i j ≤ G.edist i k + G.edist k j := G.edist_triangle
        _ ≤ (t : ℕ∞) + 1 := by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]; gcongr
        _ = ((t + 1 : ℕ) : ℕ∞) := by push_cast; rfl

/-- If `(t : ℕ∞) < G.edist i j` and `SameOffDiagSupport W (G.adjMatrix ℝ)`, then
`(W ^ t) i j = 0`. -/
theorem pow_apply_eq_zero_of_lt_edist (G : SimpleGraph V) [DecidableRel G.Adj]
    {W : Matrix V V ℝ} (hW_supp : SameOffDiagSupport W (G.adjMatrix ℝ))
    {t : ℕ} {i j : V} (ht : (t : ℕ∞) < G.edist i j) : (W ^ t) i j = 0 := by
  by_contra hne
  exact ht.not_ge (edist_le_of_pow_apply_ne_zero G hW_supp hne)

/-- If `i` and `j` are reachable in `G` and `t < G.dist i j`, then `(W ^ t) i j = 0` whenever
`SameOffDiagSupport W (G.adjMatrix ℝ)`. -/
theorem pow_apply_eq_zero_of_lt_dist (G : SimpleGraph V) [DecidableRel G.Adj]
    {W : Matrix V V ℝ} (hW_supp : SameOffDiagSupport W (G.adjMatrix ℝ))
    {t : ℕ} {i j : V} (hreach : G.Reachable i j) (ht : t < G.dist i j) : (W ^ t) i j = 0 :=
  pow_apply_eq_zero_of_lt_edist G hW_supp (hreach.coe_dist_eq_edist ▸ Nat.cast_lt.mpr ht)

private lemma pow_walk_length_apply_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    {W : Matrix V V ℝ} (hW_nonneg : ∀ i j, 0 ≤ W i j)
    (hW_supp : SameOffDiagSupport W (G.adjMatrix ℝ)) :
    ∀ {i j : V} (p : G.Walk i j), 0 < (W ^ p.length) i j
  | _, _, .nil => by simp
  | _, _, .cons hadj q => by
    rw [SimpleGraph.Walk.length_cons, pow_succ', Matrix.mul_apply]
    have hpos_uv : 0 < W _ _ := lt_of_le_of_ne (hW_nonneg _ _) (Ne.symm fun h0 ↦
      (((sameOffDiagSupport_adjMatrix_iff G W).mp hW_supp _ _ hadj.ne).mp h0) hadj)
    exact lt_of_lt_of_le (mul_pos hpos_uv (pow_walk_length_apply_pos G hW_nonneg hW_supp q))
      (Finset.single_le_sum
        (fun k _ ↦ mul_nonneg (hW_nonneg _ k) (pow_apply_nonneg_of_nonneg hW_nonneg q.length k _))
        (Finset.mem_univ _))

/-- If `W` is entrywise nonnegative, shares off-diagonal support with `G.adjMatrix ℝ`, and `i` and
`j` are reachable in `G`, then `(W ^ G.dist i j) i j > 0`. -/
theorem pow_dist_apply_pos_of_reachable (G : SimpleGraph V) [DecidableRel G.Adj]
    {W : Matrix V V ℝ} (hW_nonneg : ∀ i j, 0 ≤ W i j)
    (hW_supp : SameOffDiagSupport W (G.adjMatrix ℝ))
    {i j : V} (hreach : G.Reachable i j) : 0 < (W ^ G.dist i j) i j := by
  obtain ⟨p, _, hp_len⟩ := hreach.exists_path_of_dist
  exact hp_len ▸ pow_walk_length_apply_pos G hW_nonneg hW_supp p

end WalkPositivity

/-! ### 2. Greedy Basis Pursuit -/

section BasisPursuit
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The finite index prefix `basisPursuitPrefix a m` selected by greedy basis pursuit among
indices `< m`. -/
noncomputable def basisPursuitPrefix (a : ℕ → E) : ℕ → Finset ℕ
  | 0 => ∅
  | m + 1 => by
    classical
    exact if a m ∈ Submodule.span ℝ (a '' (basisPursuitPrefix a m : Set ℕ))
      then basisPursuitPrefix a m else insert m (basisPursuitPrefix a m)

/-- At prefix length `0`, `basisPursuitPrefix a 0` is empty. -/
@[simp, grind =] theorem basisPursuitPrefix_zero (a : ℕ → E) : basisPursuitPrefix a 0 = ∅ := by
  rfl

/-- When `a m` lies in the span of the prefix up to `m`, `basisPursuitPrefix a (m + 1)` leaves the
prefix unchanged. -/
theorem basisPursuitPrefix_succ_of_mem {a : ℕ → E} {m : ℕ}
    (hm : a m ∈ Submodule.span ℝ (a '' (basisPursuitPrefix a m : Set ℕ))) :
    basisPursuitPrefix a (m + 1) = basisPursuitPrefix a m := by
  classical
  rw [basisPursuitPrefix]
  exact ite_eq_left_iff.mpr fun h ↦ (h hm).elim

/-- When `a m` does not lie in the span of the prefix up to `m`, `basisPursuitPrefix a (m + 1)`
inserts `m` into `basisPursuitPrefix a m`. -/
theorem basisPursuitPrefix_succ_of_notMem {a : ℕ → E} {m : ℕ}
    (hm : a m ∉ Submodule.span ℝ (a '' (basisPursuitPrefix a m : Set ℕ))) :
    basisPursuitPrefix a (m + 1) = insert m (basisPursuitPrefix a m) := by
  classical
  rw [basisPursuitPrefix]
  exact ite_eq_right_iff.mpr fun h ↦ (hm h).elim

/-- When `a 0 ≠ 0`, `basisPursuitPrefix a 1 = {0}`. -/
theorem basisPursuitPrefix_one_of_ne_zero {a : ℕ → E} (ha0 : a 0 ≠ 0) :
    basisPursuitPrefix a 1 = {0} := by
  have hnot : a 0 ∉ Submodule.span ℝ (a '' (basisPursuitPrefix a 0 : Set ℕ)) := by
    simpa [basisPursuitPrefix_zero] using ha0
  simp [basisPursuitPrefix_succ_of_notMem hnot]

/-- `basisPursuitPrefix a` is monotone in the prefix length `m`. -/
theorem basisPursuitPrefix_mono (a : ℕ → E) : Monotone (basisPursuitPrefix a) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  classical
  by_cases hm : a m ∈ Submodule.span ℝ (a '' (basisPursuitPrefix a m : Set ℕ))
  · rw [basisPursuitPrefix_succ_of_mem hm]
  · rw [basisPursuitPrefix_succ_of_notMem hm]; exact Finset.subset_insert m _

/-- Every index `t` belonging to `basisPursuitPrefix a m` satisfies `t < m`. -/
theorem lt_of_mem_basisPursuitPrefix {a : ℕ → E} :
    ∀ {m t : ℕ}, t ∈ basisPursuitPrefix a m → t < m
  | 0, _, ht => by simp [basisPursuitPrefix_zero] at ht
  | m + 1, t, ht => by
    classical
    by_cases hm : a m ∈ Submodule.span ℝ (a '' (basisPursuitPrefix a m : Set ℕ))
    · rw [basisPursuitPrefix_succ_of_mem hm] at ht
      exact Nat.lt_succ_of_lt (lt_of_mem_basisPursuitPrefix ht)
    · rw [basisPursuitPrefix_succ_of_notMem hm, Finset.mem_insert] at ht
      rcases ht with rfl | ht
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (lt_of_mem_basisPursuitPrefix ht)

private lemma mem_basisPursuitPrefix_of_mem_succ_of_ne {a : ℕ → E} {m t : ℕ}
    (ht : t ∈ basisPursuitPrefix a (m + 1)) (hne : t ≠ m) : t ∈ basisPursuitPrefix a m := by
  classical
  by_cases hm : a m ∈ Submodule.span ℝ (a '' (basisPursuitPrefix a m : Set ℕ))
  · rwa [basisPursuitPrefix_succ_of_mem hm] at ht
  · rw [basisPursuitPrefix_succ_of_notMem hm, Finset.mem_insert] at ht
    exact ht.resolve_left hne

private lemma mem_basisPursuitPrefix_of_mem_add {a : ℕ → E} {m t : ℕ} (hlt : t < m) :
    ∀ d : ℕ, t ∈ basisPursuitPrefix a (m + d) → t ∈ basisPursuitPrefix a m
  | 0, hd => by simpa using hd
  | d + 1, hd => by
    rw [← add_assoc] at hd
    exact mem_basisPursuitPrefix_of_mem_add hlt d
      (mem_basisPursuitPrefix_of_mem_succ_of_ne hd (by omega))

/-- The set of indices selected by the greedy basis pursuit procedure on `a : ℕ → E`. -/
noncomputable def basisPursuitIdxSet (a : ℕ → E) : Set ℕ := ⋃ m, (basisPursuitPrefix a m : Set ℕ)

/-- Definitional unfolding of `basisPursuitIdxSet`. -/
theorem basisPursuitIdxSet_def (a : ℕ → E) :
    basisPursuitIdxSet a = ⋃ m, (basisPursuitPrefix a m : Set ℕ) := by
  rfl

/-- Membership characterization for `basisPursuitIdxSet`. -/
@[simp, grind =] theorem mem_basisPursuitIdxSet_iff {a : ℕ → E} {t : ℕ} :
    t ∈ basisPursuitIdxSet a ↔ ∃ m, t ∈ basisPursuitPrefix a m := by simp [basisPursuitIdxSet]

/-- An index `t` belongs to `basisPursuitPrefix a m` iff `t ∈ basisPursuitIdxSet a` and
`t < m`. -/
theorem mem_basisPursuitPrefix_iff_mem_idxSet_and_lt {a : ℕ → E} {m t : ℕ} :
    t ∈ basisPursuitPrefix a m ↔ t ∈ basisPursuitIdxSet a ∧ t < m := by
  refine ⟨fun ht ↦ ⟨mem_basisPursuitIdxSet_iff.mpr ⟨m, ht⟩, lt_of_mem_basisPursuitPrefix ht⟩, ?_⟩
  rintro ⟨ht_idx, hlt⟩
  obtain ⟨k, hk⟩ := mem_basisPursuitIdxSet_iff.mp ht_idx
  rcases le_or_gt k m with hkm | hmk
  · exact basisPursuitPrefix_mono a hkm hk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk.le
    exact mem_basisPursuitPrefix_of_mem_add hlt d hk

/-- An index `m` belongs to `basisPursuitIdxSet a` iff `a m` does not lie in the span of the
previously selected prefix `basisPursuitPrefix a m`. -/
theorem mem_basisPursuitIdxSet_iff_notMem_span {a : ℕ → E} {m : ℕ} :
    m ∈ basisPursuitIdxSet a ↔
      a m ∉ Submodule.span ℝ (a '' (basisPursuitPrefix a m : Set ℕ)) := by
  constructor
  · intro hm hspan
    have hm_succ : m ∈ basisPursuitPrefix a (m + 1) :=
      mem_basisPursuitPrefix_iff_mem_idxSet_and_lt.mpr ⟨hm, Nat.lt_succ_self m⟩
    rw [basisPursuitPrefix_succ_of_mem hspan] at hm_succ
    exact (lt_of_mem_basisPursuitPrefix hm_succ).ne rfl
  · intro hnot
    refine mem_basisPursuitIdxSet_iff.mpr ⟨m + 1, ?_⟩
    rw [basisPursuitPrefix_succ_of_notMem hnot]; exact Finset.mem_insert_self m _

/-- The image set $\mathcal{B}(\{\mathbf{a}_i\}_{i=0}^\infty)$ of vectors selected by greedy basis
pursuit. -/
noncomputable def basisPursuit (a : ℕ → E) : Set E := a '' basisPursuitIdxSet a

/-- Definitional unfolding of `basisPursuit`. -/
theorem basisPursuit_def (a : ℕ → E) : basisPursuit a = a '' basisPursuitIdxSet a := by
  rfl

/-- Membership characterization for `basisPursuit`. -/
@[simp, grind =] theorem mem_basisPursuit_iff {a : ℕ → E} {x : E} :
    x ∈ basisPursuit a ↔ ∃ t ∈ basisPursuitIdxSet a, a t = x := by
  rfl

/-- The vectors indexed by `basisPursuitIdxSet a` are `ℝ`-linearly independent. -/
theorem linearIndependent_basisPursuitIdxSet (a : ℕ → E) :
    LinearIndependent ℝ (fun i : basisPursuitIdxSet a ↦ a i.1) := by
  classical
  refine linearIndependent_iff'.mpr fun s c hc ↦ ?_
  by_contra hne; push Not at hne
  let t : Finset (basisPursuitIdxSet a) := s.filter fun i ↦ c i ≠ 0
  obtain ⟨i₀, hi₀_s, hi₀_c⟩ := hne
  obtain ⟨m, hm_mem, hm_max⟩ :=
    Finset.exists_max_image t Subtype.val ⟨i₀, Finset.mem_filter.mpr ⟨hi₀_s, hi₀_c⟩⟩
  have hm_c : c m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
  have hsum_t : ∑ i ∈ t, c i • a i.1 = 0 := by
    have hflt : ∑ i ∈ t, c i • a i.1 = ∑ i ∈ s, c i • a i.1 :=
      Finset.sum_subset (Finset.filter_subset _ s) fun i hi_s hi_not ↦ by
        have hci : c i = 0 := by
          by_contra hci_ne; exact hi_not (Finset.mem_filter.mpr ⟨hi_s, hci_ne⟩)
        simp [hci]
    exact hflt.trans hc
  rw [← Finset.add_sum_erase t _ hm_mem] at hsum_t
  have ham : a m.1 = ∑ j ∈ t.erase m, (-(c m)⁻¹ * c j) • a j.1 := by
    have hcm_eq : c m • a m.1 = - ∑ j ∈ t.erase m, c j • a j.1 :=
      eq_neg_of_add_eq_zero_left hsum_t
    calc a m.1 = (c m)⁻¹ • (- ∑ j ∈ t.erase m, c j • a j.1) := by
            rw [← hcm_eq, smul_smul, inv_mul_cancel₀ hm_c, one_smul]
      _ = ∑ j ∈ t.erase m, -((c m)⁻¹ • c j • a j.1) := by
            rw [smul_neg, Finset.smul_sum, Finset.sum_neg_distrib]
      _ = ∑ j ∈ t.erase m, (-(c m)⁻¹ * c j) • a j.1 :=
            Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, neg_mul, neg_smul]
  have hmem_span : a m.1 ∈ Submodule.span ℝ (a '' (basisPursuitPrefix a m.1 : Set ℕ)) := by
    rw [ham]
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    obtain ⟨hj_ne, hj_mem⟩ := Finset.mem_erase.mp hj
    have hj_lt : j.1 < m.1 :=
      lt_of_le_of_ne (hm_max j hj_mem) (fun heq ↦ hj_ne (Subtype.ext heq))
    have hj_pref : j.1 ∈ basisPursuitPrefix a m.1 :=
      mem_basisPursuitPrefix_iff_mem_idxSet_and_lt.mpr ⟨j.2, hj_lt⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.1, hj_pref, rfl⟩)
  exact (mem_basisPursuitIdxSet_iff_notMem_span.mp m.2) hmem_span

/-- The sequence `a` is injective on `basisPursuitIdxSet a`. -/
theorem injOn_basisPursuitIdxSet (a : ℕ → E) : Set.InjOn a (basisPursuitIdxSet a) := by
  intro i hi j hj hij
  have hinj := (linearIndependent_basisPursuitIdxSet a).injective
  exact congrArg Subtype.val (@hinj ⟨i, hi⟩ ⟨j, hj⟩ hij)

/-- The basis pursuit subset `basisPursuit a` is `ℝ`-linearly independent. -/
theorem linearIndependent_basisPursuit (a : ℕ → E) :
    LinearIndependent ℝ (fun x : basisPursuit a ↦ (x : E)) := by
  let e : basisPursuitIdxSet a ≃ basisPursuit a :=
    Equiv.Set.imageOfInjOn a (basisPursuitIdxSet a) (injOn_basisPursuitIdxSet a)
  have hcomp : ((fun i : basisPursuitIdxSet a ↦ a i.1) ∘ e.symm) =
      fun x : basisPursuit a ↦ (x : E) :=
    funext fun x ↦ congrArg Subtype.val (e.apply_symm_apply x)
  exact hcomp ▸ (linearIndependent_basisPursuitIdxSet a).comp e.symm e.symm.injective

/-- Every `a i` lies in the span of the basis-pursuit elements selected at indices `t ≤ i`. -/
theorem mem_span_basisPursuit_of_le (a : ℕ → E) (i : ℕ) :
    a i ∈ Submodule.span ℝ (a '' { t ∈ basisPursuitIdxSet a | t ≤ i }) := by
  by_cases hi : i ∈ basisPursuitIdxSet a
  · exact Submodule.subset_span ⟨i, ⟨hi, le_rfl⟩, rfl⟩
  · have hmem : a i ∈ Submodule.span ℝ (a '' (basisPursuitPrefix a i : Set ℕ)) := by
      by_contra hnot; exact hi (mem_basisPursuitIdxSet_iff_notMem_span.mpr hnot)
    refine Submodule.span_mono (Set.image_mono fun t ht ↦ ?_) hmem
    obtain ⟨ht_idx, ht_lt⟩ := mem_basisPursuitPrefix_iff_mem_idxSet_and_lt.mp ht
    exact ⟨ht_idx, ht_lt.le⟩

/-- Every term `a i` lies in `Submodule.span ℝ (basisPursuit a)`. -/
theorem mem_span_basisPursuit (a : ℕ → E) (i : ℕ) : a i ∈ Submodule.span ℝ (basisPursuit a) :=
  Submodule.span_mono (Set.image_mono (Set.sep_subset _ _)) (mem_span_basisPursuit_of_le a i)

section FiniteDim
variable [FiniteDimensional ℝ E]

/-- In a finite-dimensional real vector space, `basisPursuitIdxSet a` is finite. -/
theorem finite_basisPursuitIdxSet (a : ℕ → E) : (basisPursuitIdxSet a).Finite := by
  have : Finite (basisPursuitIdxSet a) := (linearIndependent_basisPursuitIdxSet a).finite
  exact Set.toFinite _

/-- In a finite-dimensional real vector space, `basisPursuit a` is finite. -/
theorem finite_basisPursuit (a : ℕ → E) : (basisPursuit a).Finite := by
  exact (finite_basisPursuitIdxSet a).image a

/-- The cardinality of `basisPursuit a` is at most `Module.finrank ℝ E`. -/
theorem ncard_basisPursuit_le_finrank (a : ℕ → E) :
    (basisPursuit a).ncard ≤ Module.finrank ℝ E := by
  let _ : Fintype (basisPursuit a) := (finite_basisPursuit a).fintype
  rw [Set.ncard_eq_toFinset_card _ (finite_basisPursuit a), Set.Finite.card_toFinset]
  exact (linearIndependent_basisPursuit a).fintype_card_le_finrank

/-- The finite set of basis-pursuit indices of `a` in a finite-dimensional real vector space. -/
noncomputable def basisPursuitIdxFinset (a : ℕ → E) : Finset ℕ :=
  (finite_basisPursuitIdxSet a).toFinset

/-- Definitional unfolding of `basisPursuitIdxFinset`. -/
theorem basisPursuitIdxFinset_def (a : ℕ → E) :
    basisPursuitIdxFinset a = (finite_basisPursuitIdxSet a).toFinset := by
  rfl

/-- Membership in `basisPursuitIdxFinset a` agrees with `basisPursuitIdxSet a`. -/
@[simp, grind =] theorem mem_basisPursuitIdxFinset {a : ℕ → E} {t : ℕ} :
    t ∈ basisPursuitIdxFinset a ↔ t ∈ basisPursuitIdxSet a := by
  exact Set.Finite.mem_toFinset (finite_basisPursuitIdxSet a)

/-- The increasing enumeration `0 = t_0 < t_1 < ... < t_{k-1}` of `basisPursuitIdxFinset a`. -/
noncomputable def basisPursuitOrderEmb (a : ℕ → E) :
    Fin (basisPursuitIdxFinset a).card ↪o ℕ := (basisPursuitIdxFinset a).orderEmbOfFin rfl

/-- Definitional unfolding of `basisPursuitOrderEmb`. -/
theorem basisPursuitOrderEmb_def (a : ℕ → E) :
    basisPursuitOrderEmb a = (basisPursuitIdxFinset a).orderEmbOfFin rfl := by
  rfl

/-- **Greedy basis pursuit guarantees on finite-dimensional real spaces**: when `a 0 ≠ 0`,
`basisPursuit a` is finite and linearly independent, its ordered index set is nonempty starting at
`0 = t_0 < t_1 < ... < t_{k-1}`, and every `a i` lies in the span of `{a (t_s) | s ≤ r}` where
`r` is the largest index with `t_r ≤ i`. -/
theorem basisPursuit_lemma {a : ℕ → E} (ha0 : a 0 ≠ 0) :
    (basisPursuit a).Finite ∧
      LinearIndependent ℝ (fun x : basisPursuit a ↦ (x : E)) ∧
      ∃ hcard : 0 < (basisPursuitIdxFinset a).card,
        basisPursuitOrderEmb a ⟨0, hcard⟩ = 0 ∧
        StrictMono (basisPursuitOrderEmb a) ∧
        ∀ i : ℕ, ∃ r : Fin (basisPursuitIdxFinset a).card,
          basisPursuitOrderEmb a r ≤ i ∧
          (∀ s : Fin (basisPursuitIdxFinset a).card, basisPursuitOrderEmb a s ≤ i → s ≤ r) ∧
          a i ∈ Submodule.span ℝ
            (Set.range fun s : { s : Fin (basisPursuitIdxFinset a).card // s ≤ r } ↦
              a (basisPursuitOrderEmb a s.1)) := by
  have h0_mem : 0 ∈ basisPursuitIdxFinset a := mem_basisPursuitIdxFinset.mpr
    (mem_basisPursuitIdxSet_iff.mpr ⟨1, by simp [basisPursuitPrefix_one_of_ne_zero ha0]⟩)
  have hcard : 0 < (basisPursuitIdxFinset a).card := Finset.card_pos.mpr ⟨0, h0_mem⟩
  have h0_emb : basisPursuitOrderEmb a ⟨0, hcard⟩ = 0 := by
    rw [basisPursuitOrderEmb_def, Finset.orderEmbOfFin_zero rfl hcard]
    exact le_antisymm (Finset.min'_le _ 0 h0_mem) (Nat.zero_le _)
  refine ⟨finite_basisPursuit a, linearIndependent_basisPursuit a, hcard, h0_emb,
    (basisPursuitOrderEmb a).strictMono, fun i ↦ ?_⟩
  let S := Finset.univ.filter fun s : Fin (basisPursuitIdxFinset a).card ↦
    basisPursuitOrderEmb a s ≤ i
  have hS_ne : S.Nonempty := ⟨⟨0, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
  let r := S.max' hS_ne
  have hr_le : basisPursuitOrderEmb a r ≤ i := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
  have hr_max : ∀ s : Fin (basisPursuitIdxFinset a).card, basisPursuitOrderEmb a s ≤ i → s ≤ r :=
    fun s hs ↦ S.le_max' s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)
  refine ⟨r, hr_le, hr_max, Submodule.span_mono ?_ (mem_span_basisPursuit_of_le a i)⟩
  rintro _ ⟨t, ⟨ht_idx, ht_le⟩, rfl⟩
  have ht_range : t ∈ Set.range (basisPursuitOrderEmb a) := by
    rw [basisPursuitOrderEmb_def, Finset.range_orderEmbOfFin]
    exact mem_basisPursuitIdxFinset.mpr ht_idx
  obtain ⟨s, rfl⟩ := ht_range
  exact ⟨⟨s, hr_max s ht_le⟩, rfl⟩

/-- Greedy basis pursuit guarantees specialized to sequences `a : ℕ → (Fin n → ℝ)`. -/
theorem basisPursuit_lemma_fin {n : ℕ} {a : ℕ → (Fin n → ℝ)} (ha0 : a 0 ≠ 0) :
    (basisPursuit a).Finite ∧
      LinearIndependent ℝ (fun x : basisPursuit a ↦ (x : Fin n → ℝ)) ∧
      ∃ hcard : 0 < (basisPursuitIdxFinset a).card,
        basisPursuitOrderEmb a ⟨0, hcard⟩ = 0 ∧
        StrictMono (basisPursuitOrderEmb a) ∧
        ∀ i : ℕ, ∃ r : Fin (basisPursuitIdxFinset a).card,
          basisPursuitOrderEmb a r ≤ i ∧
          (∀ s : Fin (basisPursuitIdxFinset a).card, basisPursuitOrderEmb a s ≤ i → s ≤ r) ∧
          a i ∈ Submodule.span ℝ
            (Set.range fun s : { s : Fin (basisPursuitIdxFinset a).card // s ≤ r } ↦
              a (basisPursuitOrderEmb a s.1)) :=
  basisPursuit_lemma ha0

end FiniteDim
end BasisPursuit

/-! ### 3. Mutual-Information PDF Formula and Linear-Span Invariance -/

section MutualInfoPDF

/-- **PDF formula for mutual information**: when `X`, `Y`, and `(X, Y)` admit probability density
functions with respect to σ-finite reference measures `μ₁`, `μ₂`, and `μ₁.prod μ₂`, and
`mutualInfoRV X Y P ≠ ⊤`, `(mutualInfoRV X Y P).toReal` equals
`∫ z, f_{XY}(z) * log (f_{XY}(z) / (f_X(z.1) * f_Y(z.2))) ∂(μ₁.prod μ₂)`. -/
theorem toReal_mutualInfoRV_eq_integral_pdf_mul_log {Ω E₁ E₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E₁] [MeasurableSpace E₂]
    (X : Ω → E₁) (Y : Ω → E₂) (P : Measure Ω) [IsProbabilityMeasure P]
    (μ₁ : Measure E₁) (μ₂ : Measure E₂) [SigmaFinite μ₁] [SigmaFinite μ₂]
    [HasPDF X P μ₁] [HasPDF Y P μ₂] [HasPDF (fun ω ↦ (X ω, Y ω)) P (μ₁.prod μ₂)]
    (hfin : mutualInfoRV X Y P ≠ ⊤) :
    (mutualInfoRV X Y P).toReal =
      ∫ z, (pdf (fun ω ↦ (X ω, Y ω)) P (μ₁.prod μ₂) z).toReal *
        Real.log ((pdf (fun ω ↦ (X ω, Y ω)) P (μ₁.prod μ₂) z).toReal /
          ((pdf X P μ₁ z.1).toReal * (pdf Y P μ₂ z.2).toReal)) ∂(μ₁.prod μ₂) := by
  let ρ : Measure (E₁ × E₂) := P.map fun ω ↦ (X ω, Y ω)
  let ν : Measure (E₁ × E₂) := μ₁.prod μ₂
  let fXY := pdf (fun ω ↦ (X ω, Y ω)) P ν
  let g : E₁ × E₂ → ℝ≥0∞ := fun z ↦ pdf X P μ₁ z.1 * pdf Y P μ₂ z.2
  have hX_ae := HasPDF.aemeasurable X P μ₁; have hY_ae := HasPDF.aemeasurable Y P μ₂
  have : IsProbabilityMeasure ρ := inferInstance
  have hρ_wd : ρ = ν.withDensity fXY := map_eq_withDensity_pdf (fun ω ↦ (X ω, Y ω)) P ν
  have hg_meas : Measurable g := ((measurable_pdf X P μ₁).comp measurable_fst).mul
    ((measurable_pdf Y P μ₂).comp measurable_snd)
  have hprod_wd : ρ.fst.prod ρ.snd = ν.withDensity g := by
    rw [Measure.fst_map_prodMk₀ hX_ae hY_ae, Measure.snd_map_prodMk₀ hX_ae hY_ae,
      map_eq_withDensity_pdf X P μ₁, map_eq_withDensity_pdf Y P μ₂,
      prod_withDensity (measurable_pdf X P μ₁) (measurable_pdf Y P μ₂)]
  have hkl_ne : klDiv ρ (ρ.fst.prod ρ.snd) ≠ ⊤ := by rwa [← mutualInfo_def, ← mutualInfoRV_def]
  obtain ⟨hac, _⟩ := klDiv_ne_top_iff.mp hkl_ne
  have htoReal : (mutualInfoRV X Y P).toReal = ∫ z, llr ρ (ρ.fst.prod ρ.snd) z ∂ρ := by
    rw [mutualInfoRV_def, mutualInfo_def]; exact toReal_klDiv_of_measure_eq hac (by simp)
  have hwd_int : ∫ z, llr ρ (ρ.fst.prod ρ.snd) z ∂ρ =
      ∫ z, (fXY z).toReal * llr ρ (ρ.fst.prod ρ.snd) z ∂ν := by
    rw [hρ_wd, integral_withDensity_eq_integral_toReal_smul
      (measurable_pdf (fun ω ↦ (X ω, Y ω)) P ν) (pdf.ae_lt_top (X := fun ω ↦ (X ω, Y ω)))]; rfl
  have hρ_ac_ν : ρ ≪ ν := HasPDF.absolutelyContinuous
  have hprod_ac_ν : ρ.fst.prod ρ.snd ≪ ν := hprod_wd ▸ withDensity_absolutelyContinuous ν g
  have hrn_ae_ν : ∀ᵐ z ∂ν, fXY z ≠ 0 → ρ.rnDeriv (ρ.fst.prod ρ.snd) z = fXY z / g z := by
    have h1 := hac.ae_le (Measure.rnDeriv_eq_div hρ_ac_ν hprod_ac_ν)
    have h2 := hρ_ac_ν.ae_le (hprod_wd ▸ Measure.rnDeriv_withDensity ν hg_meas)
    have h3 : ∀ᵐ z ∂(ν.withDensity fXY), ρ.rnDeriv (ρ.fst.prod ρ.snd) z = fXY z / g z := by
      rw [← hρ_wd]; filter_upwards [h1, h2] with z hz1 hz2; rw [hz1, hz2]; rfl
    exact (ae_withDensity_iff (measurable_pdf (fun ω ↦ (X ω, Y ω)) P ν)).1 h3
  rw [htoReal, hwd_int]
  refine integral_congr_ae (hrn_ae_ν.mono fun z hdiv ↦ ?_)
  by_cases hf0 : fXY z = 0
  · dsimp only [fXY, ν] at hf0 ⊢; rw [hf0, ENNReal.toReal_zero, zero_mul, zero_mul]
  · rw [llr_def]; dsimp only; rw [hdiv hf0, ENNReal.toReal_div, ENNReal.toReal_mul]

end MutualInfoPDF

section MutualInfoLinearSpan

private lemma mutualInfoRV_pi_dotProduct_le_of_subset_span
    {Ω α ι R₁ R₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype ι] [Countable R₁]
    {P : Measure Ω} [IsProbabilityMeasure P] {M₁ : R₁ → ι → ℝ} {M₂ : R₂ → ι → ℝ}
    {Y : Ω → ι → ℝ} (hY : AEMeasurable Y P) {X : Ω → α} (hX : AEMeasurable X P)
    (hsub : ∀ r₂ : R₂, M₂ r₂ ∈ Submodule.span ℝ (Set.range M₁)) :
    mutualInfoRV (fun ω r₂ ↦ M₂ r₂ ⬝ᵥ Y ω) X P ≤
      mutualInfoRV (fun ω r₁ ↦ M₁ r₁ ⬝ᵥ Y ω) X P := by
  choose c hc using fun r₂ : R₂ ↦ Finsupp.mem_span_range_iff_exists_finsupp.mp (hsub r₂)
  let F : (R₁ → ℝ) → (R₂ → ℝ) := fun z r₂ ↦ (c r₂).sum (fun r₁ t ↦ t * z r₁)
  have hF_meas : Measurable F := measurable_pi_iff.mpr fun r₂ ↦ by
    simp only [F, Finsupp.sum]
    exact Finset.measurable_sum _ fun r₁ _ ↦ (measurable_pi_apply r₁).const_mul _
  have hcomp : (fun ω r₂ ↦ M₂ r₂ ⬝ᵥ Y ω) = F ∘ (fun ω r₁ ↦ M₁ r₁ ⬝ᵥ Y ω) := by
    funext ω r₂; dsimp only [Function.comp_apply, F]
    rw [← hc r₂, Finsupp.sum, sum_dotProduct]
    exact Finset.sum_congr rfl fun r₁ _ ↦ by rw [smul_dotProduct, smul_eq_mul]
  have hM₁ : AEMeasurable (fun ω r₁ ↦ M₁ r₁ ⬝ᵥ Y ω) P := aemeasurable_pi_iff.mpr fun r₁ ↦ by
    have hcont : Continuous (fun y : ι → ℝ ↦ M₁ r₁ ⬝ᵥ y) := by simp only [dotProduct]; fun_prop
    exact hcont.measurable.comp_aemeasurable hY
  rw [hcomp]; simpa using mutualInfoRV_comp_le hM₁ hX hF_meas measurable_id

/-- **Countable-row spanning invariance of mutual information**: if two countable families of row
vectors `M₁ : R₁ → ι → ℝ` and `M₂ : R₂ → ι → ℝ` generate the same linear span in `ι → ℝ`, then
`I(M₁ Y ; X) = I(M₂ Y ; X)`. -/
theorem mutualInfoRV_pi_dotProduct_eq_of_span_eq
    {Ω α ι R₁ R₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Fintype ι] [Countable R₁] [Countable R₂] {P : Measure Ω} [IsProbabilityMeasure P]
    {M₁ : R₁ → ι → ℝ} {M₂ : R₂ → ι → ℝ}
    {Y : Ω → ι → ℝ} (hY : AEMeasurable Y P) {X : Ω → α} (hX : AEMeasurable X P)
    (hspan : Submodule.span ℝ (Set.range M₁) = Submodule.span ℝ (Set.range M₂)) :
    mutualInfoRV (fun ω r₁ ↦ M₁ r₁ ⬝ᵥ Y ω) X P =
      mutualInfoRV (fun ω r₂ ↦ M₂ r₂ ⬝ᵥ Y ω) X P :=
  le_antisymm
    (mutualInfoRV_pi_dotProduct_le_of_subset_span hY hX fun r₁ ↦
      hspan ▸ Submodule.subset_span ⟨r₁, rfl⟩)
    (mutualInfoRV_pi_dotProduct_le_of_subset_span hY hX fun r₂ ↦
      hspan.symm ▸ Submodule.subset_span ⟨r₂, rfl⟩)

/-- **Finite-prefix spanning invariance of mutual information**: if `s ≤ r` and every vector `a j`
(`j : Fin r`) lies in the span of the first `s` vectors `a (Fin.castLE hs i)` (`i : Fin s`), then
`I(a₁ᵀ Y, ..., aᵣᵀ Y ; X) = I(a₁ᵀ Y, ..., aₛᵀ Y ; X)`. -/
theorem mutualInfoRV_dotProduct_eq_of_mem_span
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    {n r s : ℕ} (hs : s ≤ r) {Y : Ω → Fin n → ℝ} (hY : AEMeasurable Y P)
    {X : Ω → α} (hX : AEMeasurable X P) (a : Fin r → Fin n → ℝ)
    (hspan : ∀ j : Fin r,
      a j ∈ Submodule.span ℝ (Set.range fun i : Fin s ↦ a (Fin.castLE hs i))) :
    mutualInfoRV (fun ω (j : Fin r) ↦ a j ⬝ᵥ Y ω) X P =
      mutualInfoRV (fun ω (i : Fin s) ↦ a (Fin.castLE hs i) ⬝ᵥ Y ω) X P := by
  refine mutualInfoRV_pi_dotProduct_eq_of_span_eq hY hX (le_antisymm ?_ ?_)
  · refine Submodule.span_le.mpr ?_; rintro _ ⟨j, rfl⟩; exact hspan j
  · refine Submodule.span_mono ?_; rintro _ ⟨i, rfl⟩; exact ⟨Fin.castLE hs i, rfl⟩

end MutualInfoLinearSpan

end Papers.arxiv_2202_09398
