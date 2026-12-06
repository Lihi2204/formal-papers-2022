module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Armon, "A proof of the $\frac{n!}{2}$
   conjecture for hook shapes", arXiv:2203.15146 (v1), https://arxiv.org/abs/2203.15146.
   Original paper copyright (c) 2022 Sam Armon, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.GarsiaHaiman.Defs
public import PaperLib.RepresentationTheory.GarsiaHaiman.FactorialTheorem
public import PaperLib.RepresentationTheory.GarsiaHaiman.FrobeniusSeries
public import PaperLib.RepresentationTheory.GarsiaHaiman.FrobeniusPillar
public import Papers.arxiv_2203_15146.HookBasis
public import Papers.arxiv_2203_15146.OrbitHarmonics
public import TauCeti.Combinatorics.Young.Partitions

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Integer-Partition Bridges, Macdonald Positivity Background, and Dual Harmonic Counterexamples

This module formalizes the integer-partition background, motivating Garsia–Haiman and Macdonald
positivity theorems, Bergeron–Garsia $\frac{n!}{k}$ conjecture equivalence, and dual harmonic
module results and counterexamples of Sam Armon, *A proof of the $\frac{n!}{2}$ conjecture for hook
shapes* (`arXiv:2203.15146v1`):

1. **Hook integer partitions, conjugation, and worked small examples**:
   - `hookPartition`, `ofPartition_hookPartition`, `transpose_hookDiagram`, `ofPartition_conjugate`,
     `ofPartition_conjugate_hookPartition`, and `conjugate_hookPartition_parts`: identifying the
     integer partition $(a, 1^\ell) \vdash a + \ell$ with `hookDiagram a ℓ` and its conjugate with
     $(\ell + 1, 1^{a - 1})$.
   - Worked diagram `example433Diagram` (`example433Partition`) of $(4, 3, 3)$, verifying that
     `(0, 3)` and `(2, 2)` are removable corners while `(1, 2)` is a non-removable cell, and
     `card_hookFilling_two_one` verifying `#SF(2, 1) = 6`.
2. **General integer-partition Garsia–Haiman and Macdonald bridges**:
   - Bigraded $\mathfrak{S}_n$-representation decomposition
     `partitionDirectSumGarsiaHaimanBidegreeEquiv`, dimension decomposition
     `finrank_partition_garsiaHaimanModule_eq_sum_bidegree`, and character decomposition
     `partition_garsiaHaimanRep_character_eq_sum_bidegree` under standard Lean axioms.
   - Haiman's Frobenius-series reduction on integer partitions
     `partition_garsiaHaimanFrobeniusSeries_eq_of_finrank`, combined with the orbit-harmonics
     dimension `finrank_garsiaHaimanModule_hookDiagram` to establish
     `hookDiagram_garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH`,
     `hookPartition_garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH`, and
     `hookPartition_transformedMacdonaldEval_eq_sum_schurPoly` without invoking Haiman's general
     $n!$ pillar.
   - General-partition $n!$ dimension theorems `finrank_partition_garsiaHaimanModule` and
     `finrank_partition_garsiaHaimanHarmonic`, Frobenius formula
     `partition_garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH`, and Schur-positivity
     expansion `partition_transformedMacdonaldEval_eq_sum_schurPoly` with nonnegative integer
     $(t, q)$-Kostka polynomials `partitionKostkaPoly`.
   - Equivalence `bergeronGarsiaConjecture_iff_partition` between
     `YoungDiagram.BergeronGarsiaConjecture` and its integer-partition formulation via
     `cornerErasePartition`, together with the $k = 1$ specialization
     `bergeronGarsiaConjecture_partition_one`.
3. **Dual harmonic modules $D_\mu$, bidegree complementation, and derivative counterexamples under
   standard Lean axioms**:
   - Bidegree-complementing isomorphism `map_garsiaHaimanBidegree_harmonicEquiv` and
     `garsiaHaimanBidegreeHarmonicEquiv`, plus sign-twisted $\mathfrak{S}_{|\mu|}$-equivariance
     `harmonicSignRep`, `garsiaHaimanHarmonicRepEquiv`, and
     `partition_diffOpAlgHom_bivarDiagRename_garsiaHaimanDelta`.
   - Hook harmonic derivative modules `hookHarmonic`, `phiHarmonic`, `artinHarmonicBasis`, and
     proof (`disjoint_image_phiHarmonic_two_one_one_two`, `image_phiHarmonic_two_one_ne_one_two`)
     that at $n = 3$ ($\mu = (2, 1)$, $\rho = (1, 1, 1)$), the derivative sets of $SF_<(\mu)$ and
     $SF_<(\rho)$ are disjoint and unequal.
   - Explicit counterexample `remark41CounterexampleFilling` at $n = 4$ ($\mu = (4)$,
     $\rho = (3, 1)$) proving `remark41CounterexampleFilling_row_lt` and
     `phiHarmonic_remark41CounterexampleFilling_notMem_hookHarmonic`
     ($\varphi_S(\partial_X, \partial_Y)\Delta_{(4)} \notin D_{(3, 1)}$), together with the
     transpose counterexample `remark41DualCounterexampleFilling` ($\mu = (3, 1)' = (2, 1, 1)$,
     $\rho = (1^4)$).

## Main declarations

* `Papers.arxiv_2203_15146.hookPartition`,
  `Papers.arxiv_2203_15146.ofPartition_hookPartition`,
  `Papers.arxiv_2203_15146.transpose_hookDiagram`,
  `Papers.arxiv_2203_15146.example433Diagram`,
  `Papers.arxiv_2203_15146.corners_example433Diagram`,
  `Papers.arxiv_2203_15146.card_hookFilling_two_one`
* `Papers.arxiv_2203_15146.partitionDirectSumGarsiaHaimanBidegreeEquiv`,
  `Papers.arxiv_2203_15146.partitionKostkaPoly`,
  `Papers.arxiv_2203_15146.partition_garsiaHaimanFrobeniusSeries_eq_of_finrank`,
  `Papers.arxiv_2203_15146.hookDiagram_garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH`,
  `Papers.arxiv_2203_15146.finrank_partition_garsiaHaimanModule`,
  `Papers.arxiv_2203_15146.finrank_partition_garsiaHaimanHarmonic`,
  `Papers.arxiv_2203_15146.partition_garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH`,
  `Papers.arxiv_2203_15146.partition_transformedMacdonaldEval_eq_sum_schurPoly`,
  `Papers.arxiv_2203_15146.bergeronGarsiaConjecture_iff_partition`,
  `Papers.arxiv_2203_15146.bergeronGarsiaConjecture_partition_one`
* `Papers.arxiv_2203_15146.harmonicBidegree`,
  `Papers.arxiv_2203_15146.map_garsiaHaimanBidegree_harmonicEquiv`,
  `Papers.arxiv_2203_15146.garsiaHaimanBidegreeHarmonicEquiv`,
  `Papers.arxiv_2203_15146.garsiaHaimanHarmonicRepEquiv`,
  `Papers.arxiv_2203_15146.hookHarmonic`,
  `Papers.arxiv_2203_15146.phiHarmonic`,
  `Papers.arxiv_2203_15146.artinHarmonicBasis`,
  `Papers.arxiv_2203_15146.disjoint_image_phiHarmonic_two_one_one_two`,
  `Papers.arxiv_2203_15146.image_phiHarmonic_two_one_ne_one_two`,
  `Papers.arxiv_2203_15146.remark41CounterexampleFilling`,
  `Papers.arxiv_2203_15146.phiHarmonic_remark41CounterexampleFilling_notMem_hookHarmonic`

## Source correspondence

* Section 1, Schur expansion & Theorem 1.1 (`\cite{Hai01}`, lines 73–81 of
  `half-n-fact-hooks-short.tex`, `arXiv:2203.15146v1`) and Section 2, Equation
   (lines 150–155): `partitionKostkaPoly`,
  `partition_garsiaHaimanFrobeniusEval_eq_sum_schurPoly`,
  `partition_garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH`,
  `partition_transformedMacdonaldEval_eq_sum_schurPoly`.
* Section 1, Conjecture 1.2 (`\cite{BG}`, lines 84–89) and Section 4, Conjecture 4.1
  (, lines 298–303): `cornerErasePartition`,
  `ofPartition_cornerErasePartition`, `bergeronGarsiaConjecture_iff_partition`,
  `bergeronGarsiaConjecture_partition_one` (bridging to `YoungDiagram.BergeronGarsiaConjecture`).
* Section 2 (, lines 94–145): `hookPartition`, `hookPartition_parts`,
  `card_parts_hookPartition`, `ofPartition_hookPartition`, `transpose_hookDiagram`,
  `ofPartition_conjugate`, `ofPartition_conjugate_hookPartition`, `conjugate_hookPartition_parts`,
  `example433Partition`, `example433Diagram`, `ofPartition_example433Partition`,
  `mem_corners_example433Diagram_row1`, `mem_corners_example433Diagram_row3`,
  `mem_example433Diagram_row2`, `not_mem_corners_example433Diagram_row2`,
  `corners_example433Diagram`, `card_hookFilling_two_one`, `card_youngTableau_two_one`.
* Section 3 (, lines 174–205):
  - Bidegree bounds & Definition 3.1 (lines 174–190): `garsiaHaimanBidegY_ofPartition_eq_conjugate`,
    `partitionDirectSumGarsiaHaimanBidegreeEquiv`,
    `finrank_partition_garsiaHaimanModule_eq_sum_bidegree`,
    `partition_garsiaHaimanRep_character_eq_sum_bidegree`.
  - Theorem 3.1 (`\cite{Hai99}`, lines 193–199):
    `partition_garsiaHaimanFrobeniusSeries_eq_of_finrank`, plus hook-shape consequences
    `hookDiagram_garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH`,
    `hookPartition_garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH`,
    `hookPartition_transformedMacdonaldEval_eq_sum_schurPoly`.
  - Theorem 3.2 (`\cite{Hai01}`, lines 201–203):
    `finrank_partition_garsiaHaimanModule`, `finrank_partition_garsiaHaimanHarmonic`.
* Section 4, Remark 4.1 (, lines 651–665):
  - Dual harmonic isomorphism & bidegree complementation (lines 652–657, 664):
    `isWeightedHomogeneous_diffOpAlgHom_garsiaHaimanDelta`,
    `diffOpAlgHom_eq_zero_of_garsiaHaimanBideg_lt`, `harmonicBidegree`,
    `map_garsiaHaimanBidegree_harmonicEquiv`, `garsiaHaimanBidegreeHarmonicEquiv`,
    `harmonicSignRep`, `garsiaHaimanHarmonicRepEquiv`,
    `partition_diffOpAlgHom_bivarDiagRename_garsiaHaimanDelta`, `hookHarmonic`,
    `hookHarmonic_eq_garsiaHaimanHarmonicOfCard`, `hookModuleHarmonicEquiv`,
    `diffOpAlgHom_bivarDiagRename_hookDelta`, `phiHarmonic`, `phiHarmonic_ne_zero`,
    `phiHarmonic_injective`, `isWeightedHomogeneous_phiHarmonic`, `artinHarmonicBasis`.
  - Disjointness and inequality of derivative images of $SF_<(\mu)$ and $SF_<(\rho)$ (lines
    658–662): `disjoint_image_phiHarmonic_two_one_one_two`,
    `image_phiHarmonic_two_one_ne_one_two`.
  - Failure of $SF_>(\mu)$ and $SF_>(\rho)$ derivatives to lie in the opposite harmonic module
    (line 664): `remark41CounterexampleFilling`, `remark41CounterexampleFilling_rowCell`,
    `remark41CounterexampleFilling_row_lt`,
    `phiHarmonic_remark41CounterexampleFilling_notMem_hookHarmonic`,
    `remark41DualCounterexampleFilling`, `remark41DualCounterexampleFilling_colCell`,
    `remark41DualCounterexampleFilling_col_lt`,
    `phiHarmonic_remark41DualCounterexampleFilling_notMem_hookHarmonic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_15146

/-! ### 1. Hook Integer Partitions, Conjugation, and Worked Small Examples -/

section HookPartitionsAndExamples

/-- The hook integer partition $(a, 1^\ell) \vdash a + \ell$ for $1 \le a$, with multiset of parts
`{a} + Multiset.replicate ℓ 1`. -/
def hookPartition {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) : (a + ℓ).Partition where
  parts := {a} + Multiset.replicate ℓ 1
  parts_pos := by
    intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · rw [Multiset.mem_singleton.mp hx]; omega
    · rw [Multiset.eq_of_mem_replicate hx]; decide
  parts_sum := by simp

/-- Multiset of parts of `hookPartition ha ℓ`. -/
@[simp, grind =] theorem hookPartition_parts {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) :
    (hookPartition ha ℓ).parts = {a} + Multiset.replicate ℓ 1 := by rfl

/-- Length (number of nonzero parts) of `hookPartition ha ℓ` equals $\ell + 1$. -/
@[grind =] theorem card_parts_hookPartition {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) :
    (hookPartition ha ℓ).parts.card = ℓ + 1 := by
  rw [hookPartition_parts, Multiset.card_add, Multiset.card_singleton, Multiset.card_replicate,
    add_comm]

/-- The Young diagram associated to the integer partition `hookPartition ha ℓ` is precisely
`hookDiagram a ℓ`. -/
@[simp, grind =] theorem ofPartition_hookPartition {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) :
    YoungDiagram.ofPartition (hookPartition ha ℓ) = hookDiagram a ℓ := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen,
    YoungDiagram.colLen_ofPartition, mem_hookDiagram_iff ha]
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · rw [Nat.Partition.filter_pos_parts, card_parts_hookPartition]
    omega
  · rw [hookPartition_parts, Multiset.filter_add, Multiset.card_add, Multiset.filter_singleton]
    have hrep : Multiset.filter (fun x ↦ j < x) (Multiset.replicate ℓ 1) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro x hx
      rw [Multiset.eq_of_mem_replicate hx]
      omega
    rw [hrep, Multiset.card_zero, add_zero]
    split_ifs with hja
    · simp [hja]; omega
    · simp [hja]; omega

/-- Transposing `hookDiagram a ℓ` for $1 \le a$ produces `hookDiagram (ℓ + 1) (a - 1)`. -/
@[simp, grind =] theorem transpose_hookDiagram {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) :
    (hookDiagram a ℓ).transpose = hookDiagram (ℓ + 1) (a - 1) := by
  have hℓ1 : 1 ≤ ℓ + 1 := by omega
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap,
    mem_hookDiagram_iff ha, mem_hookDiagram_iff hℓ1]
  dsimp only
  omega

/-- The Young diagram of the conjugate partition `μ.conjugate` is `(ofPartition μ).transpose`. -/
theorem ofPartition_conjugate {n : ℕ} (μ : n.Partition) :
    YoungDiagram.ofPartition μ.conjugate = (YoungDiagram.ofPartition μ).transpose := by
  simp [Nat.Partition.conjugate]

/-- The Young diagram of `(hookPartition ha ℓ).conjugate` is `hookDiagram (ℓ + 1) (a - 1)`. -/
@[grind =] theorem ofPartition_conjugate_hookPartition {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) :
    YoungDiagram.ofPartition (hookPartition ha ℓ).conjugate = hookDiagram (ℓ + 1) (a - 1) := by
  rw [ofPartition_conjugate, ofPartition_hookPartition, transpose_hookDiagram ha]

/-- The conjugate of $(a, 1^\ell)$ ($1 \le a$) has parts
`{\ell + 1} + Multiset.replicate (a - 1) 1`. -/
theorem conjugate_hookPartition_parts {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) :
    (hookPartition ha ℓ).conjugate.parts = {ℓ + 1} + Multiset.replicate (a - 1) 1 := by
  have h_eq : (ℓ + 1) + (a - 1) = a + ℓ := by omega
  have hcast : ∀ {m k : ℕ} (h : m = k) (p : m.Partition),
      YoungDiagram.ofPartition (Equiv.cast (congrArg Nat.Partition h) p) =
        YoungDiagram.ofPartition p := by
    intro m k h p; subst h; rfl
  have heq : YoungDiagram.ofPartition (hookPartition ha ℓ).conjugate =
      YoungDiagram.ofPartition
        (Equiv.cast (congrArg Nat.Partition h_eq)
          (hookPartition (by omega : 1 ≤ ℓ + 1) (a - 1))) := by
    rw [ofPartition_conjugate_hookPartition ha, hcast h_eq, ofPartition_hookPartition]
  rw [YoungDiagram.ofPartition_injective heq, TauCeti.parts_equivCast h_eq, hookPartition_parts]

/-- Concrete integer partition $(4, 3, 3) \vdash 10$. -/
def example433Partition : (10 : ℕ).Partition where
  parts := {4, 3, 3}
  parts_pos := by decide
  parts_sum := by decide

/-- Young diagram of $(4, 3, 3)$ with row lengths `[4, 3, 3]`. -/
def example433Diagram : YoungDiagram :=
  YoungDiagram.ofRowLens [4, 3, 3] (by decide)

private lemma mem_example433Diagram_iff {c : ℕ × ℕ} :
    c ∈ example433Diagram ↔
      (c.1 = 0 ∧ c.2 < 4) ∨ (c.1 = 1 ∧ c.2 < 3) ∨ (c.1 = 2 ∧ c.2 < 3) := by
  rcases c with ⟨i, j⟩
  rw [YoungDiagram.mem_iff_lt_rowLen, ← example433Diagram.getD_rowLens]
  have hrl : example433Diagram.rowLens = [4, 3, 3] :=
    YoungDiagram.rowLens_ofRowLens_eq_self (by decide)
  rw [hrl]
  rcases i with _ | _ | _ | i <;> simp

/-- `example433Diagram` is the Young diagram of `example433Partition`. -/
theorem ofPartition_example433Partition :
    YoungDiagram.ofPartition example433Partition = example433Diagram := by
  apply YoungDiagram.rowLen_injective
  funext i
  rw [YoungDiagram.rowLen_ofPartition]
  have hsort : example433Partition.parts.sort (· ≥ ·) = [4, 3, 3] := by
    change (4 ::ₘ 3 ::ₘ {3} : Multiset ℕ).sort (· ≥ ·) = [4, 3, 3]
    rw [Multiset.sort_cons _ _ _ (by simp), Multiset.sort_cons _ _ _ (by simp),
      Multiset.sort_singleton]
  rw [hsort, ← example433Diagram.getD_rowLens]
  have hrl : example433Diagram.rowLens = [4, 3, 3] :=
    YoungDiagram.rowLens_ofRowLens_eq_self (by decide)
  rw [hrl]

/-- The cell `(0, 3)` at the end of the first row of `(4, 3, 3)` is a removable corner. -/
theorem mem_corners_example433Diagram_row1 : (0, 3) ∈ example433Diagram.corners := by
  rw [YoungDiagram.mem_corners, YoungDiagram.isCorner_def, mem_example433Diagram_iff,
    mem_example433Diagram_iff, mem_example433Diagram_iff]
  omega

/-- The cell `(2, 2)` at the end of the third row of `(4, 3, 3)` is a removable corner. -/
theorem mem_corners_example433Diagram_row3 : (2, 2) ∈ example433Diagram.corners := by
  rw [YoungDiagram.mem_corners, YoungDiagram.isCorner_def, mem_example433Diagram_iff,
    mem_example433Diagram_iff, mem_example433Diagram_iff]
  omega

/-- The cell `(1, 2)` at the end of the second row belongs to `example433Diagram`. -/
theorem mem_example433Diagram_row2 : (1, 2) ∈ example433Diagram := by
  rw [mem_example433Diagram_iff]
  omega

/-- The cell `(1, 2)` at the end of the second row of `(4, 3, 3)` is not removable, since `(2, 2)`
lies directly above it in French coordinates. -/
theorem not_mem_corners_example433Diagram_row2 : (1, 2) ∉ example433Diagram.corners := by
  rw [YoungDiagram.mem_corners, YoungDiagram.isCorner_def, mem_example433Diagram_iff,
    mem_example433Diagram_iff, mem_example433Diagram_iff]
  omega

/-- Exact finset of removable corners of `(4, 3, 3)`. -/
theorem corners_example433Diagram : example433Diagram.corners = {(0, 3), (2, 2)} := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_corners, YoungDiagram.isCorner_def, mem_example433Diagram_iff,
    mem_example433Diagram_iff, mem_example433Diagram_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

/-- The hook diagram $\mu = (2, 1)$ has exactly $6$ standard fillings. -/
theorem card_hookFilling_two_one : Fintype.card (HookFilling 2 1) = 6 := by
  rw [card_hookFilling (by decide : 1 ≤ 2)]
  rfl

/-- Equivalent tableau-count formulation: the partition $(2, 1)$ has $6$ standard fillings. -/
theorem card_youngTableau_two_one :
    Fintype.card
      (TauCeti.YoungTableau
        (YoungDiagram.ofPartition (hookPartition (by decide : 1 ≤ 2) 1))) = 6 := by
  rw [ofPartition_hookPartition,
    ← Fintype.card_congr (hookFillingEquivTableau (ℓ := 1) (by decide : 1 ≤ 2)),
    card_hookFilling_two_one]

end HookPartitionsAndExamples

/-! ### 2. General Integer-Partition Garsia–Haiman and Macdonald Bridges -/

section PartitionBridges

/-- For every integer partition `μ : n.Partition`, the $Y$-bidegree bound $b(\mu')$ of
`YoungDiagram.ofPartition μ` equals the $X$-bidegree bound of
`YoungDiagram.ofPartition μ.conjugate`. -/
theorem garsiaHaimanBidegY_ofPartition_eq_conjugate {n : ℕ} (μ : n.Partition) :
    (YoungDiagram.ofPartition μ).garsiaHaimanBidegY =
      (YoungDiagram.ofPartition μ.conjugate).garsiaHaimanBidegX := by
  rw [ofPartition_conjugate, YoungDiagram.garsiaHaimanBidegX_transpose]

/-- Bigraded $\mathfrak{S}_n$-representation isomorphism decomposing the Garsia–Haiman module of an
integer partition `μ : n.Partition` as the direct sum of its bihomogeneous subrepresentations over
$0 \le i \le b(\mu)$ and $0 \le j \le b(\mu')$. -/
noncomputable def partitionDirectSumGarsiaHaimanBidegreeEquiv {n : ℕ} (μ : n.Partition) :
    (Representation.directSum
      (fun p : Fin ((YoungDiagram.ofPartition μ).garsiaHaimanBidegX + 1) ×
          Fin ((YoungDiagram.ofPartition μ).garsiaHaimanBidegY + 1) ↦
        (YoungDiagram.ofPartition μ).garsiaHaimanBidegreeRep p.1.1 p.2.1)).Equiv
      (YoungDiagram.ofPartition μ).garsiaHaimanRep :=
  (YoungDiagram.ofPartition μ).directSumGarsiaHaimanBidegreeRepEquiv

/-- Bigraded `ℚ`-dimension decomposition of the Garsia–Haiman module of an integer partition
`μ : n.Partition`. -/
theorem finrank_partition_garsiaHaimanModule_eq_sum_bidegree {n : ℕ} (μ : n.Partition) :
    Module.finrank ℚ (YoungDiagram.ofPartition μ).GarsiaHaimanModule =
      ∑ i ∈ Finset.range ((YoungDiagram.ofPartition μ).garsiaHaimanBidegX + 1),
        ∑ j ∈ Finset.range ((YoungDiagram.ofPartition μ).garsiaHaimanBidegY + 1),
          Module.finrank ℚ ((YoungDiagram.ofPartition μ).garsiaHaimanBidegree i j) :=
  (YoungDiagram.ofPartition μ).finrank_garsiaHaimanModule_eq_sum_bidegree

/-- Bigraded character decomposition of `(YoungDiagram.ofPartition μ).garsiaHaimanRep`. -/
theorem partition_garsiaHaimanRep_character_eq_sum_bidegree {n : ℕ} (μ : n.Partition)
    (σ : Equiv.Perm (Fin (YoungDiagram.ofPartition μ).card)) :
    (YoungDiagram.ofPartition μ).garsiaHaimanRep.character σ =
      ∑ i ∈ Finset.range ((YoungDiagram.ofPartition μ).garsiaHaimanBidegX + 1),
        ∑ j ∈ Finset.range ((YoungDiagram.ofPartition μ).garsiaHaimanBidegY + 1),
          ((YoungDiagram.ofPartition μ).garsiaHaimanBidegreeRep i j).character σ :=
  (YoungDiagram.ofPartition μ).garsiaHaimanRep_character_eq_sum_bidegree σ

/-- Representation-theoretic $(t, q)$-Kostka multiplicity polynomial
$\widetilde{K}_{\lambda \mu}(t, q) \in \mathbb{N}[t, q]$ indexed directly by integer partitions
`lam μ : n.Partition` (`X 0 = t`, `X 1 = q`). -/
noncomputable def partitionKostkaPoly {n : ℕ} (lam μ : n.Partition) : MvPolynomial (Fin 2) ℕ :=
  (YoungDiagram.ofPartition μ).garsiaHaimanKostkaPoly
    (Equiv.cast (congrArg Nat.Partition (YoungDiagram.card_ofPartition μ).symm) lam)

/-- Definitional expansion of `partitionKostkaPoly`. -/
theorem partitionKostkaPoly_def {n : ℕ} (lam μ : n.Partition) :
    partitionKostkaPoly lam μ =
      (YoungDiagram.ofPartition μ).garsiaHaimanKostkaPoly
        (Equiv.cast (congrArg Nat.Partition (YoungDiagram.card_ofPartition μ).symm) lam) := by
  rfl

private lemma schurPoly_equivCast {m k : ℕ} (h : m = k) (d : ℕ) (p : m.Partition) :
    TauCeti.schurPoly (Fin d) ℂ (Equiv.cast (congrArg Nat.Partition h) p) =
      TauCeti.schurPoly (Fin d) ℂ p := by
  subst h; rfl

/-- Schur-basis expansion of the bigraded Frobenius series of `(YoungDiagram.ofPartition μ)` in $d$
variables over `lam : n.Partition` with nonnegative integer coefficients `partitionKostkaPoly lam μ`
under standard Lean axioms. -/
theorem partition_garsiaHaimanFrobeniusEval_eq_sum_schurPoly {n : ℕ} (μ : n.Partition) (d : ℕ) :
    (YoungDiagram.ofPartition μ).garsiaHaimanFrobeniusEval d =
      ∑ lam : n.Partition,
        MvPolynomial.rename Sum.inl
          (MvPolynomial.map (Nat.castRingHom ℂ) (partitionKostkaPoly lam μ)) *
          MvPolynomial.rename Sum.inr (TauCeti.schurPoly (Fin d) ℂ lam) := by
  rw [(YoungDiagram.ofPartition μ).garsiaHaimanFrobeniusEval_eq_sum_schurPoly d]
  let e : n.Partition ≃ (YoungDiagram.ofPartition μ).card.Partition :=
    Equiv.cast (congrArg Nat.Partition (YoungDiagram.card_ofPartition μ).symm)
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [partitionKostkaPoly_def, schurPoly_equivCast (YoungDiagram.card_ofPartition μ).symm]

/-- **Haiman's Frobenius-series reduction for integer partitions**: if `μ : n.Partition` satisfies
`Module.finrank ℚ (YoungDiagram.ofPartition μ).GarsiaHaimanModule = n.factorial`, then its bigraded
Frobenius series equals `(YoungDiagram.ofPartition μ).transformedMacdonaldH`. -/
theorem partition_garsiaHaimanFrobeniusSeries_eq_of_finrank {n : ℕ} (μ : n.Partition)
    (hdim : Module.finrank ℚ (YoungDiagram.ofPartition μ).GarsiaHaimanModule = n.factorial) :
    (YoungDiagram.ofPartition μ).garsiaHaimanFrobeniusSeries =
      (YoungDiagram.ofPartition μ).transformedMacdonaldH :=
  PaperLib.YoungDiagram.garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH_of_finrank _
    (hdim.trans (congrArg Nat.factorial (YoungDiagram.card_ofPartition μ).symm))

/-- **Hook-shape Frobenius formula without Haiman's $n!$ pillar**: combining Haiman's 1999
Frobenius-series reduction directly with the unconditional orbit-harmonics dimension
`finrank_garsiaHaimanModule_hookDiagram` establishes $\mathrm{Frob}_{\mathcal{H}_{(a, 1^\ell)}} =
\widetilde{H}_{(a, 1^\ell)}$ for every hook diagram $(a, 1^\ell)$ ($1 \le a$). -/
theorem hookDiagram_garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH {a : ℕ} (ha : 1 ≤ a)
    (ℓ : ℕ) :
    (hookDiagram a ℓ).garsiaHaimanFrobeniusSeries = (hookDiagram a ℓ).transformedMacdonaldH := by
  apply PaperLib.YoungDiagram.garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH_of_finrank
  rw [finrank_garsiaHaimanModule_hookDiagram ha ℓ, card_hookDiagram ha ℓ]

/-- Integer-partition form of `hookDiagram_garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH` on
`hookPartition ha ℓ`, proved using only Haiman's Frobenius-series reduction and orbit harmonics. -/
theorem hookPartition_garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH {a : ℕ} (ha : 1 ≤ a)
    (ℓ : ℕ) :
    (YoungDiagram.ofPartition (hookPartition ha ℓ)).garsiaHaimanFrobeniusSeries =
      (YoungDiagram.ofPartition (hookPartition ha ℓ)).transformedMacdonaldH := by
  apply partition_garsiaHaimanFrobeniusSeries_eq_of_finrank
  rw [ofPartition_hookPartition, finrank_garsiaHaimanModule_hookDiagram ha ℓ]

/-- Schur-positivity expansion of $\widetilde{H}_{(a, 1^\ell)}(z_0, \ldots, z_{d-1}; t, q)$ over
`lam : (a + ℓ).Partition`, proved using only Haiman's Frobenius-series reduction and orbit
harmonics. -/
theorem hookPartition_transformedMacdonaldEval_eq_sum_schurPoly {a : ℕ} (ha : 1 ≤ a) (ℓ d : ℕ) :
    (YoungDiagram.ofPartition (hookPartition ha ℓ)).transformedMacdonaldEval d =
      ∑ lam : (a + ℓ).Partition,
        MvPolynomial.rename Sum.inl
          (MvPolynomial.map (Nat.castRingHom ℂ) (partitionKostkaPoly lam (hookPartition ha ℓ))) *
          MvPolynomial.rename Sum.inr (TauCeti.schurPoly (Fin d) ℂ lam) := by
  have heval := congrFun (hookPartition_garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH ha ℓ) d
  simp only [YoungDiagram.garsiaHaimanFrobeniusSeries_apply,
    YoungDiagram.transformedMacdonaldH_apply] at heval
  rw [← heval, partition_garsiaHaimanFrobeniusEval_eq_sum_schurPoly]

/-- **Haiman's $n!$ theorem for integer partitions**: for every `μ : n.Partition`,
`Module.finrank ℚ (YoungDiagram.ofPartition μ).GarsiaHaimanModule = n.factorial`. -/
theorem finrank_partition_garsiaHaimanModule {n : ℕ} (μ : n.Partition) :
    Module.finrank ℚ (YoungDiagram.ofPartition μ).GarsiaHaimanModule = n.factorial := by
  rw [(YoungDiagram.ofPartition μ).finrank_garsiaHaimanModule, YoungDiagram.card_ofPartition]

/-- Harmonic derivative form of Haiman's $n!$ theorem for integer partitions `μ : n.Partition`. -/
theorem finrank_partition_garsiaHaimanHarmonic {n : ℕ} (μ : n.Partition) :
    Module.finrank ℚ (YoungDiagram.ofPartition μ).garsiaHaimanHarmonic = n.factorial := by
  rw [(YoungDiagram.ofPartition μ).finrank_garsiaHaimanHarmonic, YoungDiagram.card_ofPartition]

/-- **Bigraded Frobenius formula for transformed Macdonald polynomials on integer partitions**: for
every `μ : n.Partition`, `(YoungDiagram.ofPartition μ).garsiaHaimanFrobeniusSeries =
(YoungDiagram.ofPartition μ).transformedMacdonaldH`. -/
theorem partition_garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH {n : ℕ} (μ : n.Partition) :
    (YoungDiagram.ofPartition μ).garsiaHaimanFrobeniusSeries =
      (YoungDiagram.ofPartition μ).transformedMacdonaldH :=
  PaperLib.YoungDiagram.garsiaHaimanFrobeniusSeries_eq_transformedMacdonaldH
    (YoungDiagram.ofPartition μ)

/-- **Macdonald Schur-positivity theorem on integer partitions**: for every `μ : n.Partition` and
alphabet size `d : ℕ`, `(YoungDiagram.ofPartition μ).transformedMacdonaldEval d` expands in the
Schur basis `TauCeti.schurPoly (Fin d) ℂ lam` (`lam : n.Partition`) with nonnegative integer
$(t, q)$-Kostka polynomials `partitionKostkaPoly lam μ : MvPolynomial (Fin 2) ℕ`. -/
theorem partition_transformedMacdonaldEval_eq_sum_schurPoly {n : ℕ} (μ : n.Partition) (d : ℕ) :
    (YoungDiagram.ofPartition μ).transformedMacdonaldEval d =
      ∑ lam : n.Partition,
        MvPolynomial.rename Sum.inl
          (MvPolynomial.map (Nat.castRingHom ℂ) (partitionKostkaPoly lam μ)) *
          MvPolynomial.rename Sum.inr (TauCeti.schurPoly (Fin d) ℂ lam) := by
  rw [← PaperLib.YoungDiagram.garsiaHaimanFrobeniusEval_eq_transformedMacdonaldEval
      (YoungDiagram.ofPartition μ) d,
    partition_garsiaHaimanFrobeniusEval_eq_sum_schurPoly]

/-- Integer partition of $n$ obtained from `lam : (n + 1).Partition` by erasing a removable corner
`c : ↥(YoungDiagram.ofPartition lam).corners`. -/
def cornerErasePartition {n : ℕ} (lam : (n + 1).Partition)
    (c : ↥(YoungDiagram.ofPartition lam).corners) : n.Partition :=
  ((YoungDiagram.ofPartition lam).erase (c : ℕ × ℕ)).toPartition
    (YoungDiagram.card_erase_of_mem_corners (YoungDiagram.card_ofPartition lam) c)

/-- The Young diagram of `cornerErasePartition lam c` equals
`(YoungDiagram.ofPartition lam).erase c`. -/
@[simp, grind =] theorem ofPartition_cornerErasePartition {n : ℕ} (lam : (n + 1).Partition)
    (c : ↥(YoungDiagram.ofPartition lam).corners) :
    YoungDiagram.ofPartition (cornerErasePartition lam c) =
      (YoungDiagram.ofPartition lam).erase (c : ℕ × ℕ) :=
  YoungDiagram.ofPartition_toPartition _

private lemma finrank_harmonic_iInf_congr {n k : ℕ} {μ ν : YoungDiagram} (hνμ : ν = μ)
    (hμ : μ.card = n + 1) (hν : ν.card = n + 1) (c : Fin k ↪ ↥μ.corners) :
    ∃ c' : Fin k ↪ ↥ν.corners,
      Module.finrank ℚ
        ↥(⨅ i : Fin k,
          (μ.erase (c i : ℕ × ℕ)).garsiaHaimanHarmonicOfCard
            (YoungDiagram.card_erase_of_mem_corners hμ (c i))) =
      Module.finrank ℚ
        ↥(⨅ i : Fin k,
          (ν.erase (c' i : ℕ × ℕ)).garsiaHaimanHarmonicOfCard
            (YoungDiagram.card_erase_of_mem_corners hν (c' i))) := by
  subst hνμ
  exact ⟨c, rfl⟩

/-- Logical equivalence between `YoungDiagram.BergeronGarsiaConjecture` and its integer-partition
formulation over `lam : (n + 1).Partition` and `k`-tuples of distinct removable corners
`c : Fin k ↪ ↥(YoungDiagram.ofPartition lam).corners`. -/
theorem bergeronGarsiaConjecture_iff_partition :
    YoungDiagram.BergeronGarsiaConjecture ↔
      ∀ (n k : ℕ), 1 ≤ k → ∀ (lam : (n + 1).Partition)
        (c : Fin k ↪ ↥(YoungDiagram.ofPartition lam).corners),
        Module.finrank ℚ
          ↥(⨅ i : Fin k,
            ((YoungDiagram.ofPartition lam).erase (c i : ℕ × ℕ)).garsiaHaimanHarmonicOfCard
              (YoungDiagram.card_erase_of_mem_corners (YoungDiagram.card_ofPartition lam) (c i))) =
          n.factorial / k := by
  rw [YoungDiagram.bergeronGarsiaConjecture_iff_div]
  refine ⟨fun h n k hk lam c ↦
    h n k hk (YoungDiagram.ofPartition lam) (YoungDiagram.card_ofPartition lam) c,
    fun h n k hk μ hμ c ↦ ?_⟩
  let lam : (n + 1).Partition := μ.toPartition hμ
  obtain ⟨c', hfin⟩ := finrank_harmonic_iInf_congr (YoungDiagram.ofPartition_toPartition hμ)
    hμ (YoungDiagram.card_ofPartition lam) c
  rw [hfin, h n k hk lam c']

/-- Single-corner ($k = 1$) specialization of the Bergeron–Garsia $\frac{n!}{k}$ conjecture on
integer partitions `lam : (n + 1).Partition`. -/
theorem bergeronGarsiaConjecture_partition_one (n : ℕ) (lam : (n + 1).Partition)
    (c : Fin 1 ↪ ↥(YoungDiagram.ofPartition lam).corners) :
    Module.finrank ℚ
      ↥(⨅ i : Fin 1,
        ((YoungDiagram.ofPartition lam).erase (c i : ℕ × ℕ)).garsiaHaimanHarmonicOfCard
          (YoungDiagram.card_erase_of_mem_corners (YoungDiagram.card_ofPartition lam) (c i))) =
      n.factorial / 1 := by
  rw [Nat.div_one]
  simpa using PaperLib.YoungDiagram.bergeronGarsiaConjecture_one n (YoungDiagram.ofPartition lam)
    (YoungDiagram.card_ofPartition lam) c

end PartitionBridges

/-! ### 3. Dual Harmonic Modules, Bidegree Complementation, and Derivative Counterexamples -/

section DualHarmonicRemark

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- Evaluating any bihomogeneous polynomial `f` of bidegree `(i, j)` as a differential operator on
`μ.garsiaHaimanDelta` produces a bihomogeneous polynomial of complementary bidegree
`(μ.garsiaHaimanBidegX - i, μ.garsiaHaimanBidegY - j)`. -/
theorem isWeightedHomogeneous_diffOpAlgHom_garsiaHaimanDelta (μ : YoungDiagram) {i j : ℕ}
    {f : MvPolynomial (Fin μ.card ⊕ Fin μ.card) ℚ}
    (hf : MvPolynomial.IsWeightedHomogeneous (MvPolynomial.bivarWeight μ.card) f (i, j)) :
    MvPolynomial.IsWeightedHomogeneous (MvPolynomial.bivarWeight μ.card)
      (MvPolynomial.diffOpAlgHom f μ.garsiaHaimanDelta)
      (μ.garsiaHaimanBidegX - i, μ.garsiaHaimanBidegY - j) :=
  hf.diffOpAlgHom_bivarWeight μ.isWeightedHomogeneous_garsiaHaimanDelta

/-- Any bihomogeneous polynomial `f` of bidegree `(i, j)` with `μ.garsiaHaimanBidegX < i` or
`μ.garsiaHaimanBidegY < j` annihilates `μ.garsiaHaimanDelta`. -/
theorem diffOpAlgHom_eq_zero_of_garsiaHaimanBideg_lt (μ : YoungDiagram) {i j : ℕ}
    {f : MvPolynomial (Fin μ.card ⊕ Fin μ.card) ℚ}
    (hf : MvPolynomial.IsWeightedHomogeneous (MvPolynomial.bivarWeight μ.card) f (i, j))
    (hlt : μ.garsiaHaimanBidegX < i ∨ μ.garsiaHaimanBidegY < j) :
    MvPolynomial.diffOpAlgHom f μ.garsiaHaimanDelta = 0 :=
  hf.diffOpAlgHom_eq_zero_of_bivarWeight_lt μ.isWeightedHomogeneous_garsiaHaimanDelta hlt

/-- Bihomogeneous component $(D_\mu)_{i, j}$ of the dual harmonic derivative module
`μ.garsiaHaimanHarmonic` in bidegree `(i, j)`. -/
noncomputable def harmonicBidegree (μ : YoungDiagram) (i j : ℕ) :
    Submodule ℚ (MvPolynomial (Fin μ.card ⊕ Fin μ.card) ℚ) :=
  μ.garsiaHaimanHarmonic ⊓
    MvPolynomial.weightedHomogeneousSubmodule ℚ (MvPolynomial.bivarWeight μ.card) (i, j)

/-- Definitional expansion of `harmonicBidegree`. -/
theorem harmonicBidegree_def (μ : YoungDiagram) (i j : ℕ) :
    harmonicBidegree μ i j =
      μ.garsiaHaimanHarmonic ⊓
        MvPolynomial.weightedHomogeneousSubmodule ℚ (MvPolynomial.bivarWeight μ.card) (i, j) := by
  rfl

/-- Membership characterization for `harmonicBidegree μ i j`. -/
@[simp, grind =] theorem mem_harmonicBidegree_iff {μ : YoungDiagram} {i j : ℕ}
    {g : MvPolynomial (Fin μ.card ⊕ Fin μ.card) ℚ} :
    g ∈ harmonicBidegree μ i j ↔
      g ∈ μ.garsiaHaimanHarmonic ∧
        MvPolynomial.IsWeightedHomogeneous (MvPolynomial.bivarWeight μ.card) g (i, j) :=
  Iff.rfl

/-- **Bidegree-complementing property of `garsiaHaimanModuleHarmonicEquiv`**: for every `(i, j)`
with `i ≤ μ.garsiaHaimanBidegX` and `j ≤ μ.garsiaHaimanBidegY`, the harmonic duality isomorphism
maps `μ.garsiaHaimanBidegree i j` onto the complementary bihomogeneous harmonic subspace
`harmonicBidegree μ (μ.garsiaHaimanBidegX - i) (μ.garsiaHaimanBidegY - j)`. -/
theorem map_garsiaHaimanBidegree_harmonicEquiv (μ : YoungDiagram) {i j : ℕ}
    (hi : i ≤ μ.garsiaHaimanBidegX) (hj : j ≤ μ.garsiaHaimanBidegY) :
    (μ.garsiaHaimanBidegree i j).map
        (μ.garsiaHaimanHarmonic.subtype.comp μ.garsiaHaimanModuleHarmonicEquiv.toLinearMap) =
      harmonicBidegree μ (μ.garsiaHaimanBidegX - i) (μ.garsiaHaimanBidegY - j) := by
  classical
  set bx := μ.garsiaHaimanBidegX
  set by_ := μ.garsiaHaimanBidegY
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨f, hf, rfl⟩ := μ.mem_garsiaHaimanBidegree_iff.mp hx
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe,
      YoungDiagram.coe_garsiaHaimanModuleHarmonicEquiv_mk, mem_harmonicBidegree_iff]
    exact ⟨YoungDiagram.mem_garsiaHaimanHarmonic_iff.mpr ⟨f, rfl⟩,
      isWeightedHomogeneous_diffOpAlgHom_garsiaHaimanDelta μ hf⟩
  · intro g hg
    obtain ⟨hg_harm, hg_wh⟩ := mem_harmonicBidegree_iff.mp hg
    obtain ⟨F, rfl⟩ := YoungDiagram.mem_garsiaHaimanHarmonic_iff.mp hg_harm
    let f₀ := MvPolynomial.weightedHomogeneousComponent (MvPolynomial.bivarWeight μ.card) (i, j) F
    have hf₀_wh : MvPolynomial.IsWeightedHomogeneous (MvPolynomial.bivarWeight μ.card) f₀ (i, j) :=
      MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous (i, j) F
    refine ⟨Ideal.Quotient.mk μ.garsiaHaimanIdeal f₀, μ.mk_mem_garsiaHaimanBidegree hf₀_wh, ?_⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe,
      YoungDiagram.coe_garsiaHaimanModuleHarmonicEquiv_mk]
    have hsum : F = ∑ p ∈ Finset.image (Finsupp.weight (MvPolynomial.bivarWeight μ.card)) F.support,
        MvPolynomial.weightedHomogeneousComponent (MvPolynomial.bivarWeight μ.card) p F := by
      conv_lhs => rw [← MvPolynomial.sum_weightedHomogeneousComponent
        (MvPolynomial.bivarWeight μ.card) F]
      rw [finsum_eq_sum_of_support_subset]
      intro p hp; rw [Function.mem_support] at hp
      by_contra hnot
      exact hp (MvPolynomial.weightedHomogeneousComponent_eq_zero_of_notMem _ F p hnot)
    have hcomp_self := hg_wh.weightedHomogeneousComponent_same
    symm
    rw [← hcomp_self]
    conv_lhs =>
      arg 2; arg 1; rw [hsum]
    rw [map_sum, LinearMap.coe_sum, Finset.sum_apply, map_sum]
    by_cases hij_mem :
        (i, j) ∈ Finset.image (Finsupp.weight (MvPolynomial.bivarWeight μ.card)) F.support
    · rw [Finset.sum_eq_single (i, j)]
      · exact (isWeightedHomogeneous_diffOpAlgHom_garsiaHaimanDelta μ
          hf₀_wh).weightedHomogeneousComponent_same
      · intro p _ hp_ne
        have hp_wh : MvPolynomial.IsWeightedHomogeneous (MvPolynomial.bivarWeight μ.card)
            (MvPolynomial.weightedHomogeneousComponent (MvPolynomial.bivarWeight μ.card) p F)
            (p.1, p.2) :=
          MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous p F
        by_cases hlt : bx < p.1 ∨ by_ < p.2
        · rw [diffOpAlgHom_eq_zero_of_garsiaHaimanBideg_lt μ hp_wh hlt, map_zero]
        · push Not at hlt
          refine (isWeightedHomogeneous_diffOpAlgHom_garsiaHaimanDelta μ
            hp_wh).weightedHomogeneousComponent_ne _ ?_
          intro heq; apply hp_ne
          have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
          dsimp at h1 h2; ext <;> omega
      · intro hnot; exact absurd hij_mem hnot
    · have hf₀_zero : f₀ = 0 :=
        MvPolynomial.weightedHomogeneousComponent_eq_zero_of_notMem _ F (i, j) hij_mem
      rw [hf₀_zero, map_zero, LinearMap.zero_apply]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp_ne : p ≠ (i, j) := fun hpeq ↦ hij_mem (hpeq ▸ hp)
      have hp_wh : MvPolynomial.IsWeightedHomogeneous (MvPolynomial.bivarWeight μ.card)
          (MvPolynomial.weightedHomogeneousComponent (MvPolynomial.bivarWeight μ.card) p F)
          (p.1, p.2) :=
        MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous p F
      by_cases hlt : bx < p.1 ∨ by_ < p.2
      · rw [diffOpAlgHom_eq_zero_of_garsiaHaimanBideg_lt μ hp_wh hlt, map_zero]
      · push Not at hlt
        refine (isWeightedHomogeneous_diffOpAlgHom_garsiaHaimanDelta μ
          hp_wh).weightedHomogeneousComponent_ne _ ?_
        intro heq; apply hp_ne
        have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
        dsimp at h1 h2; ext <;> omega

/-- Explicit bidegree-complementing `ℚ`-linear isomorphism
$(\mathcal{H}_\mu)_{i, j} \xrightarrow{\sim} (D_\mu)_{b(\mu) - i,\, b(\mu') - j}$ for
`i ≤ μ.garsiaHaimanBidegX` and `j ≤ μ.garsiaHaimanBidegY`. -/
noncomputable def garsiaHaimanBidegreeHarmonicEquiv (μ : YoungDiagram) {i j : ℕ}
    (hi : i ≤ μ.garsiaHaimanBidegX) (hj : j ≤ μ.garsiaHaimanBidegY) :
    ↥(μ.garsiaHaimanBidegree i j) ≃ₗ[ℚ]
      ↥(harmonicBidegree μ (μ.garsiaHaimanBidegX - i) (μ.garsiaHaimanBidegY - j)) :=
  let φ := μ.garsiaHaimanHarmonic.subtype.comp μ.garsiaHaimanModuleHarmonicEquiv.toLinearMap
  let f : ↥(μ.garsiaHaimanBidegree i j) →ₗ[ℚ]
      ↥(harmonicBidegree μ (μ.garsiaHaimanBidegX - i) (μ.garsiaHaimanBidegY - j)) :=
    (φ.comp (μ.garsiaHaimanBidegree i j).subtype).codRestrict _ fun x ↦ by
      rw [← map_garsiaHaimanBidegree_harmonicEquiv μ hi hj]
      exact Submodule.mem_map_of_mem x.2
  let hinj : Function.Injective φ :=
    (Submodule.subtype_injective _).comp μ.garsiaHaimanModuleHarmonicEquiv.injective
  LinearEquiv.ofBijective f
    ⟨fun x₁ x₂ h ↦ Subtype.ext (hinj (congrArg
        (Subtype.val : ↥(harmonicBidegree μ (μ.garsiaHaimanBidegX - i)
          (μ.garsiaHaimanBidegY - j)) → _) h)),
      fun y ↦ by
        have hy : y.1 ∈ (μ.garsiaHaimanBidegree i j).map φ := by
          rw [map_garsiaHaimanBidegree_harmonicEquiv μ hi hj]; exact y.2
        obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp hy
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩

/-- Pointwise coercion of `garsiaHaimanBidegreeHarmonicEquiv`. -/
@[simp, grind =] theorem coe_garsiaHaimanBidegreeHarmonicEquiv_apply (μ : YoungDiagram) {i j : ℕ}
    (hi : i ≤ μ.garsiaHaimanBidegX) (hj : j ≤ μ.garsiaHaimanBidegY)
    (x : ↥(μ.garsiaHaimanBidegree i j)) :
    ((garsiaHaimanBidegreeHarmonicEquiv μ hi hj x :
        ↥(harmonicBidegree μ (μ.garsiaHaimanBidegX - i) (μ.garsiaHaimanBidegY - j))) :
      MvPolynomial (Fin μ.card ⊕ Fin μ.card) ℚ) =
      (μ.garsiaHaimanModuleHarmonicEquiv x.1 : MvPolynomial (Fin μ.card ⊕ Fin μ.card) ℚ) := by
  rfl

/-- Sign-twisted diagonal $\mathfrak{S}_{|\mu|}$-representation on `μ.garsiaHaimanHarmonic`, sending
`σ` to `g ↦ Equiv.Perm.sign σ • bivarDiagRename σ g`. -/
noncomputable def harmonicSignRep (μ : YoungDiagram) :
    Representation ℚ (Equiv.Perm (Fin μ.card)) μ.garsiaHaimanHarmonic where
  toFun σ :=
    { toFun := fun g ↦
        ⟨((Equiv.Perm.sign σ : ℤ) : ℚ) • MvPolynomial.bivarDiagRename σ g.1,
          μ.garsiaHaimanHarmonic.smul_mem _
            (μ.bivarDiagRename_mem_garsiaHaimanHarmonic σ g.2)⟩
      map_add' := fun g₁ g₂ ↦ Subtype.ext (by simp [map_add, smul_add])
      map_smul' := fun c g ↦ Subtype.ext <| by
        change ((Equiv.Perm.sign σ : ℤ) : ℚ) • MvPolynomial.bivarDiagRename σ (c • g.1) =
          c • (((Equiv.Perm.sign σ : ℤ) : ℚ) • MvPolynomial.bivarDiagRename σ g.1)
        rw [map_smul, smul_comm] }
  map_one' := LinearMap.ext fun g ↦ Subtype.ext (by simp)
  map_mul' σ τ := LinearMap.ext fun g ↦ Subtype.ext <| by
    change ((Equiv.Perm.sign (σ * τ) : ℤ) : ℚ) • MvPolynomial.bivarDiagRename (σ * τ) g.1 =
      ((Equiv.Perm.sign σ : ℤ) : ℚ) •
        MvPolynomial.bivarDiagRename σ
          (((Equiv.Perm.sign τ : ℤ) : ℚ) • MvPolynomial.bivarDiagRename τ g.1)
    rw [map_mul, Units.val_mul, Int.cast_mul, MvPolynomial.bivarDiagRename_mul_apply,
      map_smul, smul_smul]

/-- Equivariant `Equiv.Perm (Fin μ.card)`-representation isomorphism between `μ.garsiaHaimanRep`
and `harmonicSignRep μ` induced by `μ.garsiaHaimanModuleHarmonicEquiv`. -/
noncomputable def garsiaHaimanHarmonicRepEquiv (μ : YoungDiagram) :
    μ.garsiaHaimanRep.Equiv (harmonicSignRep μ) :=
  Representation.Equiv.mk μ.garsiaHaimanModuleHarmonicEquiv fun σ ↦
    LinearMap.ext fun x ↦ Subtype.ext <| by
      change (μ.garsiaHaimanModuleHarmonicEquiv (μ.garsiaHaimanRep σ x) :
          MvPolynomial (Fin μ.card ⊕ Fin μ.card) ℚ) =
        ((Equiv.Perm.sign σ : ℤ) : ℚ) •
          MvPolynomial.bivarDiagRename σ (μ.garsiaHaimanModuleHarmonicEquiv x)
      rw [μ.coe_garsiaHaimanModuleHarmonicEquiv_rep, Units.smul_def, Int.cast_smul_eq_zsmul]

/-- Partition-level twisted $\mathfrak{S}_n$-action law for differential operators on
`(YoungDiagram.ofPartition μ).garsiaHaimanDelta`. -/
theorem partition_diffOpAlgHom_bivarDiagRename_garsiaHaimanDelta {n : ℕ} (μ : n.Partition)
    (σ : Equiv.Perm (Fin (YoungDiagram.ofPartition μ).card))
    (f : MvPolynomial (Fin (YoungDiagram.ofPartition μ).card ⊕
      Fin (YoungDiagram.ofPartition μ).card) ℚ) :
    MvPolynomial.diffOpAlgHom (MvPolynomial.bivarDiagRename σ f)
        (YoungDiagram.ofPartition μ).garsiaHaimanDelta =
      Equiv.Perm.sign σ •
        MvPolynomial.bivarDiagRename σ
          (MvPolynomial.diffOpAlgHom f (YoungDiagram.ofPartition μ).garsiaHaimanDelta) :=
  (YoungDiagram.ofPartition μ).diffOpAlgHom_bivarDiagRename_garsiaHaimanDelta σ f

/-! #### Hook Harmonic Spaces `D_{(a, 1^ℓ)}` and Disjointness at `n = 3` -/

/-- Dual harmonic derivative module $D_{(a, 1^\ell)} \subseteq \mathbb{Q}[X, Y]$ spanned by all
constant-coefficient partial derivatives of `hookDelta a ℓ` inside `HookPoly a ℓ`. -/
noncomputable def hookHarmonic (a ℓ : ℕ) : Submodule ℚ (HookPoly a ℓ) :=
  MvPolynomial.biexponentHarmonic (hookCells a ℓ)

/-- Definitional expansion of `hookHarmonic`. -/
theorem hookHarmonic_def (a ℓ : ℕ) :
    hookHarmonic a ℓ = MvPolynomial.biexponentHarmonic (hookCells a ℓ) := by rfl

/-- Membership characterization for `hookHarmonic a ℓ`. -/
@[simp, grind =] theorem mem_hookHarmonic_iff {a ℓ : ℕ} {g : HookPoly a ℓ} :
    g ∈ hookHarmonic a ℓ ↔ ∃ f : HookPoly a ℓ, MvPolynomial.diffOpAlgHom f (hookDelta a ℓ) = g := by
  rw [hookHarmonic_def, MvPolynomial.mem_biexponentHarmonic_iff, hookDelta_def]

/-- `hookHarmonic a ℓ` coincides with `(hookDiagram a ℓ).garsiaHaimanHarmonicOfCard` in
`HookPoly a ℓ` whenever $1 \le a$. -/
theorem hookHarmonic_eq_garsiaHaimanHarmonicOfCard {a ℓ : ℕ} (ha : 1 ≤ a) :
    hookHarmonic a ℓ =
      (hookDiagram a ℓ).garsiaHaimanHarmonicOfCard (card_hookDiagram ha ℓ) := by
  rw [hookHarmonic_def, YoungDiagram.garsiaHaimanHarmonicOfCard_eq_biexponentHarmonic]
  let e₁ : Fin (a + ℓ) ≃ ↥(hookDiagram a ℓ).cells := (canonicalHookFilling ha).symm
  let e₂ : Fin (a + ℓ) ≃ ↥(hookDiagram a ℓ).cells :=
    (finCongr (card_hookDiagram ha ℓ)).symm.trans (hookDiagram a ℓ).garsiaHaimanCellEquiv
  let τ : Equiv.Perm (Fin (a + ℓ)) := e₁.trans e₂.symm
  have hcomp : hookCells a ℓ = (fun j ↦ (e₂ j : ℕ × ℕ)) ∘ τ := by
    funext j
    simp [τ, e₁, e₂, hookCells_eq_canonicalHookFilling ha]
  rw [hcomp, MvPolynomial.biexponentHarmonic_comp_perm]
  rfl

/-- Canonical `ℚ`-linear isomorphism `HookGHModule a ℓ ≃ₗ[ℚ] hookHarmonic a ℓ` sending
`f + hookIdeal a ℓ` to `diffOpAlgHom f (hookDelta a ℓ)`. -/
noncomputable def hookModuleHarmonicEquiv (a ℓ : ℕ) :
    HookGHModule a ℓ ≃ₗ[ℚ] hookHarmonic a ℓ :=
  let φ₀ : HookPoly a ℓ →ₗ[ℚ] hookHarmonic a ℓ :=
    (MvPolynomial.diffOpAlgHom.toLinearMap.flip (hookDelta a ℓ)).codRestrict (hookHarmonic a ℓ)
      fun f ↦ mem_hookHarmonic_iff.mpr ⟨f, rfl⟩
  let φ : HookGHModule a ℓ →ₗ[ℚ] hookHarmonic a ℓ :=
    Submodule.liftQ ((hookIdeal a ℓ).restrictScalars ℚ) φ₀ fun f hf ↦
      Subtype.ext (mem_hookIdeal_iff.mp hf)
  LinearEquiv.ofBijective φ
    ⟨fun x₁ x₂ h ↦ by
        obtain ⟨f₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
        obtain ⟨f₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
        apply Ideal.Quotient.eq.mpr
        rw [mem_hookIdeal_iff, map_sub, LinearMap.sub_apply, sub_eq_zero]
        exact congrArg Subtype.val h,
      fun y ↦ by
        obtain ⟨f, hf⟩ := mem_hookHarmonic_iff.mp y.2
        exact ⟨Ideal.Quotient.mk (hookIdeal a ℓ) f, Subtype.ext hf⟩⟩

/-- Pointwise action of `hookModuleHarmonicEquiv` on quotient classes. -/
@[simp, grind =] theorem coe_hookModuleHarmonicEquiv_mk (a ℓ : ℕ) (f : HookPoly a ℓ) :
    (hookModuleHarmonicEquiv a ℓ (Ideal.Quotient.mk (hookIdeal a ℓ) f) : HookPoly a ℓ) =
      MvPolynomial.diffOpAlgHom f (hookDelta a ℓ) := by
  rfl

/-- Twisted $\mathfrak{S}_{a + \ell}$-equivariance of differential operators acting on
`hookDelta a ℓ`. -/
theorem diffOpAlgHom_bivarDiagRename_hookDelta (a ℓ : ℕ) (σ : Equiv.Perm (Fin (a + ℓ)))
    (f : HookPoly a ℓ) :
    MvPolynomial.diffOpAlgHom (MvPolynomial.bivarDiagRename σ f) (hookDelta a ℓ) =
      Equiv.Perm.sign σ •
        MvPolynomial.bivarDiagRename σ (MvPolynomial.diffOpAlgHom f (hookDelta a ℓ)) := by
  have h := MvPolynomial.bivarDiagRename_diffOpAlgHom σ f (hookDelta a ℓ)
  rw [hookDelta_def, MvPolynomial.bivarDiagRename_biexponentDelta, Units.smul_def,
    ← Int.cast_smul_eq_zsmul ℚ, map_smul, Int.cast_smul_eq_zsmul, ← Units.smul_def] at h
  rw [hookDelta_def, h, smul_smul, Int.units_mul_self, one_smul]

/-- Dual harmonic derivative image $\varphi_S(\partial_X, \partial_Y)\Delta_{(a, 1^\ell)}$ of the
Artin monomial `phiPoly ha S`. -/
noncomputable def phiHarmonic {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) : HookPoly a ℓ :=
  MvPolynomial.diffOpAlgHom (phiPoly ha S) (hookDelta a ℓ)

/-- Definitional expansion of `phiHarmonic`. -/
theorem phiHarmonic_def {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) :
    phiHarmonic ha S = MvPolynomial.diffOpAlgHom (phiPoly ha S) (hookDelta a ℓ) := by rfl

/-- Every `phiHarmonic ha S` belongs to `hookHarmonic a ℓ`. -/
theorem phiHarmonic_mem_hookHarmonic {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) :
    phiHarmonic ha S ∈ hookHarmonic a ℓ :=
  mem_hookHarmonic_iff.mpr ⟨phiPoly ha S, rfl⟩

/-- Every harmonic basis polynomial `phiHarmonic ha S` is nonzero. -/
theorem phiHarmonic_ne_zero {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) :
    phiHarmonic ha S ≠ 0 := by
  intro h0
  have hmem : phiPoly ha S ∈ hookIdeal a ℓ := mem_hookIdeal_iff.mpr h0
  have hmk0 : artinBasisHook ha ℓ S = 0 := by
    rw [artinBasisHook_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact hmem
  exact (artinBasisHook ha ℓ).ne_zero S hmk0

/-- Transported Artin basis of the dual harmonic space `hookHarmonic a ℓ` for $1 \le a$. -/
noncomputable def artinHarmonicBasis {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) :
    Module.Basis (HookFilling a ℓ) ℚ (hookHarmonic a ℓ) :=
  (artinBasisHook ha ℓ).map (hookModuleHarmonicEquiv a ℓ)

/-- Coercion of `artinHarmonicBasis ha ℓ S` to `HookPoly a ℓ` equals `phiHarmonic ha S`. -/
@[simp, grind =] theorem coe_artinHarmonicBasis_apply {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ)
    (S : HookFilling a ℓ) :
    ((artinHarmonicBasis ha ℓ S : hookHarmonic a ℓ) : HookPoly a ℓ) = phiHarmonic ha S := by
  simp [artinHarmonicBasis, phiHarmonic_def]

/-- Distinct standard fillings yield distinct harmonic derivative polynomials `phiHarmonic ha S`. -/
theorem phiHarmonic_injective {a ℓ : ℕ} (ha : 1 ≤ a) :
    Function.Injective (phiHarmonic (ℓ := ℓ) ha) := fun S₁ S₂ h ↦
  (artinHarmonicBasis ha ℓ).injective (Subtype.ext (by simpa using h))

/-- `phiHarmonic ha S` is bihomogeneous of complementary bidegree
`((hookDiagram a ℓ).garsiaHaimanBidegX - (colInv ha S).card,
  (hookDiagram a ℓ).garsiaHaimanBidegY - (rowInv ha S).card)`. -/
theorem isWeightedHomogeneous_phiHarmonic {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) :
    MvPolynomial.IsWeightedHomogeneous (MvPolynomial.bivarWeight (a + ℓ)) (phiHarmonic ha S)
      ((hookDiagram a ℓ).garsiaHaimanBidegX - (colInv ha S).card,
        (hookDiagram a ℓ).garsiaHaimanBidegY - (rowInv ha S).card) := by
  have hΔ := MvPolynomial.isWeightedHomogeneous_biexponentDelta (hookCells a ℓ)
  rw [sum_fst_hookCells ha, sum_snd_hookCells ha, ← hookDelta_def] at hΔ
  exact (isWeightedHomogeneous_phiPoly ha S).diffOpAlgHom_bivarWeight hΔ

private lemma canonicalHookFilling_rowCell {a ℓ : ℕ} (ha : 1 ≤ a) (j : Fin a) :
    canonicalHookFilling (ℓ := ℓ) ha (rowCell ha j) = ⟨j.1, by omega⟩ := by
  apply (canonicalHookFilling (ℓ := ℓ) ha).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Subtype.ext
  rw [coe_canonicalHookFilling_symm ha, ite_eq_left j.2, coe_rowCell]

private lemma canonicalHookFilling_one_colCell (i : Fin 4) :
    canonicalHookFilling (a := 1) (ℓ := 3) (by decide : 1 ≤ 1)
      (colCell (by decide : 1 ≤ 1) i) = i := by
  apply (canonicalHookFilling (a := 1) (ℓ := 3) (by decide : 1 ≤ 1)).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Subtype.ext
  rw [coe_canonicalHookFilling_symm (by decide : 1 ≤ 1), coe_colCell]
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · rw [ite_eq_left (by omega : i.1 < 1)]; exact Prod.ext hi0 hi0.symm
  · rw [ite_eq_right (by omega : ¬ i.1 < 1)]; exact Prod.ext (by dsimp; omega) rfl

/-- **Disjointness of derivative images of $SF_<(\mu)$ and $SF_<(\rho)$ at $n = 3$**: for
$\mu = (2, 1)$ (`HookFilling 2 1`) and $\rho = (1, 1, 1)$ (`HookFilling 1 2`), the finsets
$\{\varphi_S(\partial_X, \partial_Y)\Delta_\mu : S \in SF_<(\mu)\}$ and
$\{\varphi_T(\partial_X, \partial_Y)\Delta_\rho : T \in SF_<(\rho)\}$ in
`MvPolynomial (Fin 3 ⊕ Fin 3) ℚ` are disjoint. -/
theorem disjoint_image_phiHarmonic_two_one_one_two :
    Disjoint
      ((Finset.univ.filter fun S : HookFilling 2 1 ↦
          S (rowCell (by decide : 1 ≤ 2) 0) < S (rowCell (by decide : 1 ≤ 2) 1)).image
        (fun S ↦ (phiHarmonic (a := 2) (ℓ := 1) (by decide : 1 ≤ 2) S :
          MvPolynomial (Fin 3 ⊕ Fin 3) ℚ)))
      ((Finset.univ.filter fun T : HookFilling 1 2 ↦
          T (colCell (by decide : 1 ≤ 1) 2) < T (colCell (by decide : 1 ≤ 1) 0)).image
        (fun T ↦ (phiHarmonic (a := 1) (ℓ := 2) (by decide : 1 ≤ 1) T :
          MvPolynomial (Fin 3 ⊕ Fin 3) ℚ))) := by
  rw [Finset.disjoint_left]
  intro g hgS hgT
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hgS
  obtain ⟨T, _, hTS⟩ := Finset.mem_image.mp hgT
  have hS_lt : S (rowCell (by decide : 1 ≤ 2) 0) < S (rowCell (by decide : 1 ≤ 2) 1) :=
    (Finset.mem_filter.mp hS).2
  have hrowInv_empty : rowInv (by decide : 1 ≤ 2) S = ∅ := by
    ext ⟨t, r⟩
    simp only [mem_rowInv_iff, Finset.notMem_empty, iff_false]
    rintro ⟨hrt, j₁, j₂, hj, ht, hr⟩
    fin_cases j₁ <;> fin_cases j₂ <;> simp at hj
    rw [← ht, ← hr] at hrt
    exact not_lt_of_gt hS_lt hrt
  have hwhS := isWeightedHomogeneous_phiHarmonic (a := 2) (ℓ := 1) (by decide : 1 ≤ 2) S
  rw [hrowInv_empty, Finset.card_empty, garsiaHaimanBidegY_hookDiagram (by decide : 1 ≤ 2) 1]
    at hwhS
  have hwhT := isWeightedHomogeneous_phiHarmonic (a := 1) (ℓ := 2) (by decide : 1 ≤ 1) T
  rw [garsiaHaimanBidegY_hookDiagram (by decide : 1 ≤ 1) 2] at hwhT
  obtain ⟨m, hm⟩ := MvPolynomial.exists_coeff_ne_zero
    (phiHarmonic_ne_zero (a := 2) (ℓ := 1) (by decide : 1 ≤ 2) S)
  have hmS := congrArg Prod.snd (hwhS hm)
  have hmT := congrArg Prod.snd (hwhT (hTS.symm ▸ hm))
  dsimp at hmS hmT
  omega

/-- **Inequality of derivative images of $SF_<(\mu)$ and $SF_<(\rho)$ at $n = 3$**: for
$\mu = (2, 1)$ and $\rho = (1, 1, 1)$, the finsets
$\{\varphi_S(\partial_X, \partial_Y)\Delta_\mu : S \in SF_<(\mu)\}$ and
$\{\varphi_T(\partial_X, \partial_Y)\Delta_\rho : T \in SF_<(\rho)\}$ are unequal. -/
theorem image_phiHarmonic_two_one_ne_one_two :
    ((Finset.univ.filter fun S : HookFilling 2 1 ↦
        S (rowCell (by decide : 1 ≤ 2) 0) < S (rowCell (by decide : 1 ≤ 2) 1)).image
      (fun S ↦ (phiHarmonic (a := 2) (ℓ := 1) (by decide : 1 ≤ 2) S :
        MvPolynomial (Fin 3 ⊕ Fin 3) ℚ))) ≠
    ((Finset.univ.filter fun T : HookFilling 1 2 ↦
        T (colCell (by decide : 1 ≤ 1) 2) < T (colCell (by decide : 1 ≤ 1) 0)).image
      (fun T ↦ (phiHarmonic (a := 1) (ℓ := 2) (by decide : 1 ≤ 1) T :
        MvPolynomial (Fin 3 ⊕ Fin 3) ℚ))) := by
  intro heq
  have hdisj := disjoint_image_phiHarmonic_two_one_one_two
  rw [← heq, Finset.disjoint_self_iff_empty] at hdisj
  let S₀ : HookFilling 2 1 := canonicalHookFilling (by decide : 1 ≤ 2)
  have hS₀_lt : S₀ (rowCell (by decide : 1 ≤ 2) 0) < S₀ (rowCell (by decide : 1 ≤ 2) 1) := by
    dsimp [S₀]
    rw [canonicalHookFilling_rowCell, canonicalHookFilling_rowCell]
    decide
  have hmem : (phiHarmonic (a := 2) (ℓ := 1) (by decide : 1 ≤ 2) S₀ :
      MvPolynomial (Fin 3 ⊕ Fin 3) ℚ) ∈
      (Finset.univ.filter fun S : HookFilling 2 1 ↦
        S (rowCell (by decide : 1 ≤ 2) 0) < S (rowCell (by decide : 1 ≤ 2) 1)).image
          (fun S ↦ (phiHarmonic (a := 2) (ℓ := 1) (by decide : 1 ≤ 2) S :
            MvPolynomial (Fin 3 ⊕ Fin 3) ℚ)) :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ S₀, hS₀_lt⟩)
  rw [hdisj] at hmem
  exact Finset.notMem_empty _ hmem

/-! #### Explicit Counterexamples for $SF_>(\mu)$ and $SF_>(\rho)$ Derivatives at `n = 4` -/

/-- Explicit standard filling of $\mu = (4)$ (`HookFilling 4 0`) with row $0$ equal to
`![2, 0, 3, 1]` ($S_{0, 0} = 2 > 1 = S_{0, 3}$). -/
def remark41CounterexampleFilling : HookFilling 4 0 :=
  (canonicalHookFilling (by decide : 1 ≤ 4)).trans
    { toFun := ![2, 0, 3, 1]
      invFun := ![1, 3, 0, 2]
      left_inv := by decide
      right_inv := by decide }

/-- Row-cell entries of `remark41CounterexampleFilling` equal `![2, 0, 3, 1]`. -/
@[simp, grind =] theorem remark41CounterexampleFilling_rowCell (j : Fin 4) :
    remark41CounterexampleFilling (rowCell (by decide : 1 ≤ 4) j) = ![2, 0, 3, 1] j := by
  change (![2, 0, 3, 1] : Fin 4 → Fin 4)
    (canonicalHookFilling (ℓ := 0) (by decide : 1 ≤ 4) (rowCell (by decide : 1 ≤ 4) j)) =
    ![2, 0, 3, 1] j
  rw [canonicalHookFilling_rowCell]

/-- `remark41CounterexampleFilling` satisfies $S_{0, 3} < S_{0, 0}$, witnessing membership in
$SF_>((4))$. -/
theorem remark41CounterexampleFilling_row_lt :
    remark41CounterexampleFilling (rowCell (by decide : 1 ≤ 4) 3) <
      remark41CounterexampleFilling (rowCell (by decide : 1 ≤ 4) 0) := by
  rw [remark41CounterexampleFilling_rowCell, remark41CounterexampleFilling_rowCell]
  decide

private lemma phiPoly_remark41CounterexampleFilling :
    phiPoly (by decide : 1 ≤ 4) remark41CounterexampleFilling =
      MvPolynomial.X (.inr 0) * MvPolynomial.X (.inr 1) ^ 2 := by
  have hcol : colInv (by decide : 1 ≤ 4) remark41CounterexampleFilling = ∅ := by
    ext ⟨d, c⟩
    simp only [mem_colInv_iff, Finset.notMem_empty, iff_false]
    rintro ⟨_, i₁, i₂, hi, _, _⟩
    omega
  have hrow : rowInv (by decide : 1 ≤ 4) remark41CounterexampleFilling =
      {(2, 0), (2, 1), (3, 1)} := by
    ext ⟨t, r⟩
    simp only [mem_rowInv_iff, remark41CounterexampleFilling_rowCell, Finset.mem_insert,
      Finset.mem_singleton]
    revert t r
    decide
  rw [phiPoly_def, hcol, hrow]
  simp only [Finset.prod_empty, one_mul]
  rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton]
  ring

private lemma coeff_single_le_two_of_diffOp_biexponentDelta {n : ℕ} {cells : Fin n → ℕ × ℕ}
    (v : Fin n ⊕ Fin n)
    (hcells : ∀ j : Fin n,
      (match v with | .inl _ => (cells j).1 | .inr _ => (cells j).2) ≤ 2) :
    ∀ g ∈ MvPolynomial.biexponentHarmonic cells,
      ∀ m : Fin n ⊕ Fin n →₀ ℕ, g.coeff m ≠ 0 → m v ≤ 2 := by
  classical
  let P : MvPolynomial (Fin n ⊕ Fin n) ℚ → Prop := fun p ↦ ∀ m, p.coeff m ≠ 0 → m v ≤ 2
  have hP_zero : P 0 := fun m hm ↦ absurd (by simp) hm
  have hP_add : ∀ {p q}, P p → P q → P (p + q) := fun {p q} hp hq m hm ↦ by
    change (MvPolynomial.lcoeff ℚ m) (p + q) ≠ 0 at hm
    rw [map_add, MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply] at hm
    by_cases hp0 : p.coeff m = 0
    · rw [hp0, zero_add] at hm; exact hq m hm
    · exact hp m hp0
  have hP_smul : ∀ (c : ℚ) {p}, P p → P (c • p) := fun c {p} hp m hm ↦ by
    rw [MvPolynomial.coeff_smul, smul_eq_mul] at hm
    exact hp m (right_ne_zero_of_mul hm)
  have hP_pderiv : ∀ (w : Fin n ⊕ Fin n) {p}, P p → P (MvPolynomial.pderiv w p) :=
    fun w {p} hp m hm ↦ by
      rw [MvPolynomial.coeff_pderiv] at hm
      have hle := hp (m + Finsupp.single w 1) (left_ne_zero_of_mul hm)
      rw [Finsupp.coe_add, Pi.add_apply] at hle
      omega
  have hP_diffOp : ∀ (f : MvPolynomial (Fin n ⊕ Fin n) ℚ) {p},
      P p → P (MvPolynomial.diffOpAlgHom f p) := fun f ↦ by
    induction f using MvPolynomial.induction_on with
    | C a => intro p hp; rw [MvPolynomial.diffOpAlgHom_C_apply]; exact hP_smul a hp
    | add f₁ f₂ hf₁ hf₂ =>
      intro p hp; rw [map_add, LinearMap.add_apply]; exact hP_add (hf₁ hp) (hf₂ hp)
    | mul_X f₁ w hf₁ =>
      intro p hp; rw [MvPolynomial.diffOpAlgHom_mul_apply, MvPolynomial.diffOpAlgHom_X_apply]
      exact hf₁ (hP_pderiv w hp)
  have hP_delta : P (MvPolynomial.biexponentDelta cells) := by
    rw [MvPolynomial.biexponentDelta_def, Matrix.det_apply]
    have hsum : ∀ (s : Finset (Equiv.Perm (Fin n))),
        P (∑ σ ∈ s, Equiv.Perm.sign σ •
          ∏ i : Fin n, (MvPolynomial.X (.inl (σ i)) ^ (cells i).1 *
            MvPolynomial.X (.inr (σ i)) ^ (cells i).2)) := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using hP_zero
      | insert σ s hσs ih =>
        rw [Finset.sum_insert hσs]
        refine hP_add ?_ ih
        rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ]
        refine hP_smul _ ?_
        let expσ : Fin n ⊕ Fin n →₀ ℕ :=
          ∑ i : Fin n, (Finsupp.single (Sum.inl (σ i)) (cells i).1 +
            Finsupp.single (Sum.inr (σ i)) (cells i).2)
        have hmon : (∏ i : Fin n, (MvPolynomial.X (.inl (σ i)) ^ (cells i).1 *
            MvPolynomial.X (.inr (σ i)) ^ (cells i).2 : MvPolynomial (Fin n ⊕ Fin n) ℚ)) =
            MvPolynomial.monomial expσ 1 := by
          have hterm : ∀ i : Fin n,
              (MvPolynomial.X (.inl (σ i)) ^ (cells i).1 *
                MvPolynomial.X (.inr (σ i)) ^ (cells i).2 : MvPolynomial (Fin n ⊕ Fin n) ℚ) =
              MvPolynomial.monomial (Finsupp.single (Sum.inl (σ i)) (cells i).1 +
                Finsupp.single (Sum.inr (σ i)) (cells i).2) 1 := fun i ↦ by
            rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.monomial_mul_monomial, one_mul]
          simp_rw [hterm, expσ]
          have hpr : ∀ (t : Finset (Fin n)) (ξ : Fin n → Fin n ⊕ Fin n →₀ ℕ),
              (∏ i ∈ t, (MvPolynomial.monomial (ξ i) 1 : MvPolynomial (Fin n ⊕ Fin n) ℚ)) =
                MvPolynomial.monomial (∑ i ∈ t, ξ i) 1 := fun t ξ ↦ by
            induction t using Finset.induction_on with
            | empty => simp
            | insert x t hxt iht =>
              rw [Finset.prod_insert hxt, Finset.sum_insert hxt, iht,
                MvPolynomial.monomial_mul_monomial, one_mul]
          exact hpr Finset.univ _
        rw [hmon]
        intro m hm
        rw [MvPolynomial.coeff_monomial] at hm
        split_ifs at hm with hmeq
        · subst hmeq
          rcases v with k | k
          · have hk : expσ (Sum.inl k) = (cells (σ.symm k)).1 := by
              change (Finsupp.lapply (Sum.inl k) : (Fin n ⊕ Fin n →₀ ℕ) →ₗ[ℕ] ℕ) expσ = _
              rw [map_sum, Finset.sum_eq_single (σ.symm k)]
              · simp
              · intro x _ hxne
                have hσne : σ x ≠ k :=
                  fun h ↦ hxne (σ.injective (h.trans (σ.apply_symm_apply k).symm))
                simp [hσne]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            rw [hk]; exact hcells (σ.symm k)
          · have hk : expσ (Sum.inr k) = (cells (σ.symm k)).2 := by
              change (Finsupp.lapply (Sum.inr k) : (Fin n ⊕ Fin n →₀ ℕ) →ₗ[ℕ] ℕ) expσ = _
              rw [map_sum, Finset.sum_eq_single (σ.symm k)]
              · simp
              · intro x _ hxne
                have hσne : σ x ≠ k :=
                  fun h ↦ hxne (σ.injective (h.trans (σ.apply_symm_apply k).symm))
                simp [hσne]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            rw [hk]; exact hcells (σ.symm k)
        · exact absurd rfl hm
    simpa using hsum Finset.univ
  intro g hg
  obtain ⟨f, rfl⟩ := MvPolynomial.mem_biexponentHarmonic_iff.mp hg
  exact hP_diffOp f hP_delta

/-- **Failure of $SF_>(\mu)$ derivatives to land in $D_\rho$**: at $n = 4$ ($\mu = (4)$,
$\rho = (3, 1)$), the derivative polynomial
$\varphi_S(\partial_X, \partial_Y)\Delta_{(4)}$ for `S = remark41CounterexampleFilling` does not
belong to `hookHarmonic 3 1` ($D_{(3, 1)}$). -/
theorem phiHarmonic_remark41CounterexampleFilling_notMem_hookHarmonic :
    phiHarmonic (by decide : 1 ≤ 4) remark41CounterexampleFilling ∉ hookHarmonic 3 1 := by
  classical
  intro hmem
  let e₃ : Fin 4 ⊕ Fin 4 →₀ ℕ := Finsupp.single (Sum.inr 3) 3
  have hbound := coeff_single_le_two_of_diffOp_biexponentDelta (cells := hookCells 3 1) (Sum.inr 3)
    (fun j ↦ by rw [hookCells_def]; split_ifs <;> dsimp <;> omega) _ hmem e₃
  suffices hne : (phiHarmonic (by decide : 1 ≤ 4) remark41CounterexampleFilling).coeff e₃ ≠ 0 by
    have hle := hbound hne
    simp [e₃] at hle
  rw [phiHarmonic_def, phiPoly_remark41CounterexampleFilling, sq, ← mul_assoc,
    MvPolynomial.diffOpAlgHom_mul_apply, MvPolynomial.diffOpAlgHom_mul_apply,
    MvPolynomial.diffOpAlgHom_X_apply, MvPolynomial.diffOpAlgHom_X_apply,
    MvPolynomial.diffOpAlgHom_X_apply, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
    MvPolynomial.coeff_pderiv]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ (Nat.cast_add_one_ne_zero _))
    (Nat.cast_add_one_ne_zero _)) (Nat.cast_add_one_ne_zero _)
  let m_target : Fin 4 ⊕ Fin 4 →₀ ℕ :=
    e₃ + Finsupp.single (Sum.inr 0) 1 + Finsupp.single (Sum.inr 1) 1 +
      Finsupp.single (Sum.inr 1) 1
  change (hookDelta 4 0).coeff m_target ≠ 0
  rw [hookDelta_def, MvPolynomial.biexponentDelta_def, Matrix.det_apply, MvPolynomial.coeff_sum]
  let expσ (σ : Equiv.Perm (Fin 4)) : Fin 4 ⊕ Fin 4 →₀ ℕ :=
    ∑ i : Fin 4, Finsupp.single (Sum.inr (σ i)) i.1
  have hprod_eq : ∀ σ : Equiv.Perm (Fin 4),
      (∏ i : Fin 4,
        (MvPolynomial.X (.inl (σ i)) ^ (hookCells 4 0 i).1 *
          MvPolynomial.X (.inr (σ i)) ^ (hookCells 4 0 i).2 : HookPoly 4 0)) =
        MvPolynomial.monomial (expσ σ) 1 := fun σ ↦ by
    have hterm : ∀ i : Fin 4,
        (MvPolynomial.X (.inl (σ i)) ^ (hookCells 4 0 i).1 *
          MvPolynomial.X (.inr (σ i)) ^ (hookCells 4 0 i).2 : HookPoly 4 0) =
        MvPolynomial.monomial (Finsupp.single (Sum.inr (σ i)) i.1) 1 := fun i ↦ by
      simp [hookCells_def, i.2, MvPolynomial.X_pow_eq_monomial]
    simp_rw [hterm, expσ, Fin.prod_univ_four, Fin.sum_univ_four,
      MvPolynomial.monomial_mul_monomial, one_mul]
  let σ₀ : Equiv.Perm (Fin 4) :=
    { toFun := ![2, 0, 1, 3]
      invFun := ![1, 2, 0, 3]
      left_inv := by decide
      right_inv := by decide }
  rw [Finset.sum_eq_single σ₀]
  · rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ, MvPolynomial.coeff_smul, smul_eq_mul]
    refine mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _)) ?_
    simp only [Matrix.of_apply]
    rw [hprod_eq σ₀]
    have hexp₀ : expσ σ₀ = m_target := by
      ext w
      rcases w with k | k <;> fin_cases k <;> simp [expσ, Fin.sum_univ_four, m_target, e₃, σ₀]
    rw [hexp₀]
    simp
  · intro σ _ hne
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ, MvPolynomial.coeff_smul, smul_eq_mul]
    simp only [Matrix.of_apply]
    rw [hprod_eq σ, MvPolynomial.coeff_monomial]
    suffices hne_exp : expσ σ ≠ m_target by rw [ite_eq_right hne_exp, mul_zero]
    intro heq
    apply hne
    ext i
    have hi := DFunLike.congr_fun heq.symm (Sum.inr (σ i))
    have hexp : expσ σ (Sum.inr (σ i)) = i.1 := by
      change (Finsupp.lapply (Sum.inr (σ i)) : (Fin 4 ⊕ Fin 4 →₀ ℕ) →ₗ[ℕ] ℕ) (expσ σ) = _
      rw [map_sum, Finset.sum_eq_single i]
      · simp
      · intro j _ hjne
        have hσne : σ j ≠ σ i := σ.injective.ne hjne
        simp [hσne]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    rw [hexp] at hi
    revert hi
    fin_cases i <;>
      (rcases σ _ with ⟨v, hv⟩; interval_cases v <;> simp [m_target, e₃, σ₀])
  · intro hnot; exact absurd (Finset.mem_univ σ₀) hnot

/-- Dual standard filling of $\rho = (1, 1, 1, 1)$ (`HookFilling 1 3`) with column $0$ bottom-to-top
equal to `![1, 3, 0, 2]` ($T_{3, 0} = 2 > 1 = T_{0, 0}$). -/
def remark41DualCounterexampleFilling : HookFilling 1 3 :=
  (canonicalHookFilling (by decide : 1 ≤ 1)).trans
    { toFun := ![1, 3, 0, 2]
      invFun := ![2, 0, 3, 1]
      left_inv := by decide
      right_inv := by decide }

/-- Column-cell entries of `remark41DualCounterexampleFilling` equal `![1, 3, 0, 2]`. -/
@[simp, grind =] theorem remark41DualCounterexampleFilling_colCell (i : Fin 4) :
    remark41DualCounterexampleFilling (colCell (by decide : 1 ≤ 1) i) = ![1, 3, 0, 2] i := by
  change (![1, 3, 0, 2] : Fin 4 → Fin 4)
    (canonicalHookFilling (a := 1) (ℓ := 3) (by decide : 1 ≤ 1)
      (colCell (by decide : 1 ≤ 1) i)) = ![1, 3, 0, 2] i
  rw [canonicalHookFilling_one_colCell]

/-- `remark41DualCounterexampleFilling` satisfies $T_{0, 0} < T_{3, 0}$, witnessing membership in
$SF_>((1, 1, 1, 1))$. -/
theorem remark41DualCounterexampleFilling_col_lt :
    remark41DualCounterexampleFilling (colCell (by decide : 1 ≤ 1) 0) <
      remark41DualCounterexampleFilling (colCell (by decide : 1 ≤ 1) 3) := by
  rw [remark41DualCounterexampleFilling_colCell, remark41DualCounterexampleFilling_colCell]
  decide

private lemma phiPoly_remark41DualCounterexampleFilling :
    phiPoly (by decide : 1 ≤ 1) remark41DualCounterexampleFilling =
      MvPolynomial.X (.inl 3) * MvPolynomial.X (.inl 2) ^ 2 := by
  have hrow : rowInv (by decide : 1 ≤ 1) remark41DualCounterexampleFilling = ∅ := by
    ext ⟨t, r⟩
    simp only [mem_rowInv_iff, Finset.notMem_empty, iff_false]
    rintro ⟨_, j₁, j₂, hj, _, _⟩
    omega
  have hcol : colInv (by decide : 1 ≤ 1) remark41DualCounterexampleFilling =
      {(3, 1), (2, 1), (2, 0)} := by
    ext ⟨d, c⟩
    simp only [mem_colInv_iff, remark41DualCounterexampleFilling_colCell, Finset.mem_insert,
      Finset.mem_singleton]
    revert d c
    decide
  rw [phiPoly_def, hcol, hrow]
  simp only [Finset.prod_empty, mul_one]
  rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton]
  ring

/-- **Dual failure of $SF_>(\rho)$ derivatives to land in $D_\mu$**: at $n = 4$ ($\rho = (1^4)$,
$\mu = (2, 1, 1)$), the derivative polynomial
$\varphi_T(\partial_X, \partial_Y)\Delta_{(1^4)}$ for `T = remark41DualCounterexampleFilling` does
not belong to `hookHarmonic 2 2` ($D_{(2, 1, 1)}$). -/
theorem phiHarmonic_remark41DualCounterexampleFilling_notMem_hookHarmonic :
    phiHarmonic (by decide : 1 ≤ 1) remark41DualCounterexampleFilling ∉ hookHarmonic 2 2 := by
  classical
  intro hmem
  let e₀ : Fin 4 ⊕ Fin 4 →₀ ℕ := Finsupp.single (Sum.inl 0) 3
  have hbound := coeff_single_le_two_of_diffOp_biexponentDelta (cells := hookCells 2 2) (Sum.inl 0)
    (fun j ↦ by rw [hookCells_def]; split_ifs <;> dsimp <;> omega) _ hmem e₀
  suffices hne : (phiHarmonic (by decide : 1 ≤ 1) remark41DualCounterexampleFilling).coeff e₀ ≠ 0 by
    have hle := hbound hne
    simp [e₀] at hle
  rw [phiHarmonic_def, phiPoly_remark41DualCounterexampleFilling, sq, ← mul_assoc,
    MvPolynomial.diffOpAlgHom_mul_apply, MvPolynomial.diffOpAlgHom_mul_apply,
    MvPolynomial.diffOpAlgHom_X_apply, MvPolynomial.diffOpAlgHom_X_apply,
    MvPolynomial.diffOpAlgHom_X_apply, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
    MvPolynomial.coeff_pderiv]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ (Nat.cast_add_one_ne_zero _))
    (Nat.cast_add_one_ne_zero _)) (Nat.cast_add_one_ne_zero _)
  let m_target : Fin 4 ⊕ Fin 4 →₀ ℕ :=
    e₀ + Finsupp.single (Sum.inl 3) 1 + Finsupp.single (Sum.inl 2) 1 +
      Finsupp.single (Sum.inl 2) 1
  change (hookDelta 1 3).coeff m_target ≠ 0
  rw [hookDelta_def, MvPolynomial.biexponentDelta_def, Matrix.det_apply, MvPolynomial.coeff_sum]
  let expσ (σ : Equiv.Perm (Fin 4)) : Fin 4 ⊕ Fin 4 →₀ ℕ :=
    ∑ i : Fin 4, Finsupp.single (Sum.inl (σ i)) i.1
  have hprod_eq : ∀ σ : Equiv.Perm (Fin 4),
      (∏ i : Fin 4,
        (MvPolynomial.X (.inl (σ i)) ^ (hookCells 1 3 i).1 *
          MvPolynomial.X (.inr (σ i)) ^ (hookCells 1 3 i).2 : HookPoly 1 3)) =
        MvPolynomial.monomial (expσ σ) 1 := fun σ ↦ by
    have hterm : ∀ i : Fin 4,
        (MvPolynomial.X (.inl (σ i)) ^ (hookCells 1 3 i).1 *
          MvPolynomial.X (.inr (σ i)) ^ (hookCells 1 3 i).2 : HookPoly 1 3) =
        MvPolynomial.monomial (Finsupp.single (Sum.inl (σ i)) i.1) 1 := fun i ↦ by
      have h1 : (hookCells 1 3 i).1 = i.1 := by fin_cases i <;> simp [hookCells_def]
      have h2 : (hookCells 1 3 i).2 = 0 := by fin_cases i <;> simp [hookCells_def]
      rw [h1, h2, pow_zero, mul_one, MvPolynomial.X_pow_eq_monomial]
    simp_rw [hterm, expσ, Fin.prod_univ_four, Fin.sum_univ_four,
      MvPolynomial.monomial_mul_monomial, one_mul]
  let σ₀ : Equiv.Perm (Fin 4) :=
    { toFun := ![1, 3, 2, 0]
      invFun := ![3, 0, 2, 1]
      left_inv := by decide
      right_inv := by decide }
  rw [Finset.sum_eq_single σ₀]
  · rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ, MvPolynomial.coeff_smul, smul_eq_mul]
    refine mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _)) ?_
    simp only [Matrix.of_apply]
    rw [hprod_eq σ₀]
    have hexp₀ : expσ σ₀ = m_target := by
      ext w
      rcases w with k | k <;> fin_cases k <;> simp [expσ, Fin.sum_univ_four, m_target, e₀, σ₀]
    rw [hexp₀]
    simp
  · intro σ _ hne
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ, MvPolynomial.coeff_smul, smul_eq_mul]
    simp only [Matrix.of_apply]
    rw [hprod_eq σ, MvPolynomial.coeff_monomial]
    suffices hne_exp : expσ σ ≠ m_target by rw [ite_eq_right hne_exp, mul_zero]
    intro heq
    apply hne
    ext i
    have hi := DFunLike.congr_fun heq.symm (Sum.inl (σ i))
    have hexp : expσ σ (Sum.inl (σ i)) = i.1 := by
      change (Finsupp.lapply (Sum.inl (σ i)) : (Fin 4 ⊕ Fin 4 →₀ ℕ) →ₗ[ℕ] ℕ) (expσ σ) = _
      rw [map_sum, Finset.sum_eq_single i]
      · simp
      · intro j _ hjne
        have hσne : σ j ≠ σ i := σ.injective.ne hjne
        simp [hσne]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    rw [hexp] at hi
    revert hi
    fin_cases i <;>
      (rcases σ _ with ⟨v, hv⟩; interval_cases v <;> simp [m_target, e₀, σ₀])
  · intro hnot; exact absurd (Finset.mem_univ σ₀) hnot

end DualHarmonicRemark

end Papers.arxiv_2203_15146
