module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Jiang, Mohamed Seif, Ravi Tandon, Ming
   Li, "Answering Count Queries for Genomic Data with Perfect Privacy", arXiv:2202.01806 (v1),
   https://arxiv.org/abs/2202.01806, DOI: https://doi.org/10.1109/TIFS.2023.3288812. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Model Setup and Mechanisms for Count Queries with Perfect Privacy

Core definitions for privacy-preserving count queries on genomic data sequences from
`arXiv:2202.01806v1` (Section III and Section IV):

## Main declarations

- `GenomicBase`: four-letter nucleotide alphabet $\{A, T, G, C\}$.
- `nonSensitiveQueryLocs`, `nonQueriedSensitiveLocs`, `overlapLocs`: index partitions
  $\bar{\mathcal{L}} = \mathcal{L} \setminus \mathcal{S}$,
  $\bar{\mathcal{S}} = \mathcal{S} \setminus \mathcal{L}$, and $\mathcal{L} \cap \mathcal{S}$.
- `localQueryAns`, `localQueryAnsNat`, `localQueryAnsReal`, `aggQueryAns`: per-user binary query
  indicator $A^{(k)} = \mathbbm{1}_{\{\mathbf{X}^{(k)}_{\mathcal{L}} = v_{\mathcal{L}}\}}$ and
  aggregate count $A = \sum_{k=1}^K A^{(k)}$.
- `marginalPMF`, `blockProb`, `jointMarginalPMF`, `condBlockProb`, `minCondBlockProb`,
  `overlapMismatchProb`, `dependenceRatio`: marginal and conditional block probabilities,
  overlap mismatch probability $\mathcal{E}$, and dependence ratio $R$.
- `localMech1Prob`, `localMech2Prob`, `localMech1`, `localMech2`: local binary perturbation
  mechanisms $\mathcal{M}_1^{(k)}$ and $\mathcal{M}_2^{(k)}$.
- `IsLocallyPerfectlyPrivate`, `localErrorProb`, `localAggEAE`: local perfect privacy constraint,
  per-user error probability $P_e^{(k)}$, and expected absolute error $\mathbb{E}[|Y - A|]$.
- `centralMechProb`, `centralMech`, `IsCentrallyPerfectlyPrivate`,
  `IsCentrallyPerUserPrivate`, `centralEAE`: centralized perturbation mechanism $\mu_3$,
  centralized perfect privacy, and centralized expected absolute error.

## Source correspondence

- `main.tex` (`\section{Model setup \& problem statement}`,
  `\section{Main Results}`): Section III (`main.tex:139-190`, Equations `(1)`–`(3)`), Section IV-A
  (`main.tex:194-242`, Equations `(4)`–`(8)` and unnumbered displays `main.tex:202-205`,
  `main.tex:214-219`, including ,
  , ), and Section IV-B (`main.tex:463-495`,
  Equations `(11)`–`(13)`, including ).

## Formalization Notes

None in this definitions module.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2202_01806

/-! ### Genomic Alphabet -/

/-- The four-base genomic nucleotide alphabet $\{A, T, G, C\}$. -/
inductive GenomicBase : Type
  | A : GenomicBase
  | T : GenomicBase
  | G : GenomicBase
  | C : GenomicBase
  deriving DecidableEq

/-- Equivalence between `GenomicBase` and `Fin 4`. -/
def genomicBaseEquivFin4 : GenomicBase ≃ Fin 4 where
  toFun
    | .A => 0
    | .T => 1
    | .G => 2
    | .C => 3
  invFun
    | 0 => .A
    | 1 => .T
    | 2 => .G
    | 3 => .C
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp] lemma genomicBaseEquivFin4_A : genomicBaseEquivFin4 .A = 0 := by rfl
@[simp] lemma genomicBaseEquivFin4_T : genomicBaseEquivFin4 .T = 1 := by rfl
@[simp] lemma genomicBaseEquivFin4_G : genomicBaseEquivFin4 .G = 2 := by rfl
@[simp] lemma genomicBaseEquivFin4_C : genomicBaseEquivFin4 .C = 3 := by rfl
@[simp] lemma genomicBaseEquivFin4_symm_zero : genomicBaseEquivFin4.symm 0 = .A := by rfl
@[simp] lemma genomicBaseEquivFin4_symm_one : genomicBaseEquivFin4.symm 1 = .T := by rfl
@[simp] lemma genomicBaseEquivFin4_symm_two : genomicBaseEquivFin4.symm 2 = .G := by rfl
@[simp] lemma genomicBaseEquivFin4_symm_three : genomicBaseEquivFin4.symm 3 = .C := by rfl

instance : Fintype GenomicBase :=
  Fintype.ofEquiv (Fin 4) genomicBaseEquivFin4.symm

/-- Cardinality of the four-base genomic alphabet `GenomicBase` is `4`. -/
@[simp] theorem card_genomicBase : Fintype.card GenomicBase = 4 := by
  rw [Fintype.card_congr genomicBaseEquivFin4, Fintype.card_fin]

noncomputable section

/-! ### Sequence Location Partitions -/

section LocationSetup

variable {N : ℕ} {𝒳 : Type*}

/-- Non-sensitive queried locations $\bar{\mathcal{L}} = \mathcal{L} \setminus \mathcal{S}$. -/
def nonSensitiveQueryLocs (L S : Finset (Fin N)) : Finset (Fin N) := L \ S

/-- Non-queried sensitive locations $\bar{\mathcal{S}} = \mathcal{S} \setminus \mathcal{L}$. -/
def nonQueriedSensitiveLocs (L S : Finset (Fin N)) : Finset (Fin N) := S \ L

/-- Overlap $\mathcal{L} \cap \mathcal{S}$ between queried and sensitive locations. -/
def overlapLocs (L S : Finset (Fin N)) : Finset (Fin N) := L ∩ S

/-- Definitional unfolding of `nonSensitiveQueryLocs`. -/
lemma nonSensitiveQueryLocs_def (L S : Finset (Fin N)) :
    nonSensitiveQueryLocs L S = L \ S := by rfl

/-- Definitional unfolding of `nonQueriedSensitiveLocs`. -/
lemma nonQueriedSensitiveLocs_def (L S : Finset (Fin N)) :
    nonQueriedSensitiveLocs L S = S \ L := by rfl

/-- Definitional unfolding of `overlapLocs`. -/
lemma overlapLocs_def (L S : Finset (Fin N)) :
    overlapLocs L S = L ∩ S := by rfl

/-- Membership in `nonSensitiveQueryLocs`. -/
@[simp] lemma mem_nonSensitiveQueryLocs {L S : Finset (Fin N)} {i : Fin N} :
    i ∈ nonSensitiveQueryLocs L S ↔ i ∈ L ∧ i ∉ S :=
  Finset.mem_sdiff

/-- Membership in `nonQueriedSensitiveLocs`. -/
@[simp] lemma mem_nonQueriedSensitiveLocs {L S : Finset (Fin N)} {i : Fin N} :
    i ∈ nonQueriedSensitiveLocs L S ↔ i ∈ S ∧ i ∉ L :=
  Finset.mem_sdiff

/-- Membership in `overlapLocs`. -/
@[simp] lemma mem_overlapLocs {L S : Finset (Fin N)} {i : Fin N} :
    i ∈ overlapLocs L S ↔ i ∈ L ∧ i ∈ S :=
  Finset.mem_inter

/-- `nonSensitiveQueryLocs L S` and `overlapLocs L S` are disjoint. -/
lemma disjoint_nonSensitiveQueryLocs_overlapLocs (L S : Finset (Fin N)) :
    Disjoint (nonSensitiveQueryLocs L S) (overlapLocs L S) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  exact (mem_nonSensitiveQueryLocs.mp hi1).2 (mem_overlapLocs.mp hi2).2

/-- `nonSensitiveQueryLocs L S` and `S` are disjoint. -/
lemma disjoint_nonSensitiveQueryLocs_right (L S : Finset (Fin N)) :
    Disjoint (nonSensitiveQueryLocs L S) S := by
  rw [Finset.disjoint_left]
  intro i hi
  exact (mem_nonSensitiveQueryLocs.mp hi).2

/-- `nonSensitiveQueryLocs L S ∪ overlapLocs L S = L`. -/
lemma nonSensitiveQueryLocs_union_overlapLocs (L S : Finset (Fin N)) :
    nonSensitiveQueryLocs L S ∪ overlapLocs L S = L := by
  ext i
  simp only [Finset.mem_union, mem_nonSensitiveQueryLocs, mem_overlapLocs]
  tauto

/-- `nonSensitiveQueryLocs L S = ∅` iff `L ⊆ S`. -/
lemma nonSensitiveQueryLocs_eq_empty_iff {L S : Finset (Fin N)} :
    nonSensitiveQueryLocs L S = ∅ ↔ L ⊆ S := by
  rw [nonSensitiveQueryLocs_def, Finset.sdiff_eq_empty_iff_subset]

/-- `overlapLocs L S = ∅` iff `Disjoint L S`. -/
lemma overlapLocs_eq_empty_iff {L S : Finset (Fin N)} :
    overlapLocs L S = ∅ ↔ Disjoint L S := by
  rw [overlapLocs_def, Finset.disjoint_iff_inter_eq_empty]

/-- Restrict a reference query sequence `v` on `L` to the non-sensitive queried locations
$\bar{\mathcal{L}} = \mathcal{L} \setminus \mathcal{S}$. -/
def restrictRefNonSensitive (L S : Finset (Fin N)) (v : L → 𝒳) :
    nonSensitiveQueryLocs L S → 𝒳 :=
  fun i ↦ v ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩

/-- Definitional unfolding of `restrictRefNonSensitive`. -/
lemma restrictRefNonSensitive_def (L S : Finset (Fin N)) (v : L → 𝒳) :
    restrictRefNonSensitive L S v =
      fun i ↦ v ⟨i.1, (mem_nonSensitiveQueryLocs.mp i.2).1⟩ := by rfl

/-- Restrict a reference query sequence `v` on `L` to the overlap locations
$\mathcal{L} \cap \mathcal{S}$. -/
def restrictRefOverlap (L S : Finset (Fin N)) (v : L → 𝒳) :
    overlapLocs L S → 𝒳 :=
  fun i ↦ v ⟨i.1, (Finset.mem_inter.mp i.2).1⟩

/-- Definitional unfolding of `restrictRefOverlap`. -/
lemma restrictRefOverlap_def (L S : Finset (Fin N)) (v : L → 𝒳) :
    restrictRefOverlap L S v = fun i ↦ v ⟨i.1, (mem_overlapLocs.mp i.2).1⟩ := by rfl

/-- Pointwise evaluation of `restrictRefNonSensitive`. -/
@[simp] lemma restrictRefNonSensitive_apply (L S : Finset (Fin N)) (v : L → 𝒳)
    (i : nonSensitiveQueryLocs L S) :
    restrictRefNonSensitive L S v i = v ⟨i.1, (mem_nonSensitiveQueryLocs.mp i.2).1⟩ := by rfl

/-- Pointwise evaluation of `restrictRefOverlap`. -/
@[simp] lemma restrictRefOverlap_apply (L S : Finset (Fin N)) (v : L → 𝒳)
    (i : overlapLocs L S) :
    restrictRefOverlap L S v i = v ⟨i.1, (mem_overlapLocs.mp i.2).1⟩ := by rfl

/-- Matching the reference sequence `v` on `L` is equivalent to matching `v` on both
$\bar{\mathcal{L}}$ and $\mathcal{L} \cap \mathcal{S}$. -/
theorem restrict_eq_iff_sdiff_and_inter (L S : Finset (Fin N)) (v : L → 𝒳)
    (x : Fin N → 𝒳) :
    L.restrict x = v ↔
      (nonSensitiveQueryLocs L S).restrict x = restrictRefNonSensitive L S v ∧
        (overlapLocs L S).restrict x = restrictRefOverlap L S v := by
  constructor
  · intro h
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · exact congrFun h ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩
    · exact congrFun h ⟨i.1, (Finset.mem_inter.mp i.2).1⟩
  · rintro ⟨h1, h2⟩
    funext ⟨i, hi⟩
    by_cases his : i ∈ S
    · exact congrFun h2 ⟨i, Finset.mem_inter.mpr ⟨hi, his⟩⟩
    · exact congrFun h1 ⟨i, Finset.mem_sdiff.mpr ⟨hi, his⟩⟩

/-! ### Local and Aggregate Query Answers -/

/-- Boolean indicator $A^{(k)} = \mathbbm{1}_{\{\mathbf{X}^{(k)}_{\mathcal{L}} = v_{\mathcal{L}}\}}$
for a single user sequence `x`. -/
def localQueryAns [DecidableEq 𝒳] (L : Finset (Fin N)) (v : L → 𝒳)
    (x : Fin N → 𝒳) : Bool :=
  decide (L.restrict x = v)

/-- Definitional unfolding of `localQueryAns`. -/
lemma localQueryAns_def [DecidableEq 𝒳] (L : Finset (Fin N)) (v : L → 𝒳)
    (x : Fin N → 𝒳) :
    localQueryAns L v x = decide (L.restrict x = v) := by rfl

/-- Natural-number indicator $A^{(k)} \in \{0, 1\}$ for a single user sequence `x`. -/
def localQueryAnsNat [DecidableEq 𝒳] (L : Finset (Fin N)) (v : L → 𝒳)
    (x : Fin N → 𝒳) : ℕ :=
  if localQueryAns L v x then 1 else 0

/-- Definitional unfolding of `localQueryAnsNat`. -/
lemma localQueryAnsNat_def [DecidableEq 𝒳] (L : Finset (Fin N)) (v : L → 𝒳)
    (x : Fin N → 𝒳) :
    localQueryAnsNat L v x = if localQueryAns L v x then 1 else 0 := by rfl

/-- Real-valued indicator $A^{(k)} \in \{0, 1\}$ for a single user sequence `x`. -/
def localQueryAnsReal [DecidableEq 𝒳] (L : Finset (Fin N)) (v : L → 𝒳)
    (x : Fin N → 𝒳) : ℝ :=
  if localQueryAns L v x then 1 else 0

/-- Definitional unfolding of `localQueryAnsReal`. -/
lemma localQueryAnsReal_def [DecidableEq 𝒳] (L : Finset (Fin N)) (v : L → 𝒳)
    (x : Fin N → 𝒳) :
    localQueryAnsReal L v x = if localQueryAns L v x then 1 else 0 := by rfl

/-- Casting `localQueryAnsNat` to `ℝ` equals `localQueryAnsReal`. -/
@[simp] lemma cast_localQueryAnsNat [DecidableEq 𝒳] (L : Finset (Fin N)) (v : L → 𝒳)
    (x : Fin N → 𝒳) :
    (localQueryAnsNat L v x : ℝ) = localQueryAnsReal L v x := by
  dsimp [localQueryAnsNat, localQueryAnsReal]
  split_ifs <;> simp

/-- `localQueryAnsReal` is nonnegative. -/
lemma localQueryAnsReal_nonneg [DecidableEq 𝒳] (L : Finset (Fin N)) (v : L → 𝒳)
    (x : Fin N → 𝒳) :
    0 ≤ localQueryAnsReal L v x := by
  dsimp [localQueryAnsReal]; split_ifs <;> norm_num

/-- `localQueryAnsReal` is at most `1`. -/
lemma localQueryAnsReal_le_one [DecidableEq 𝒳] (L : Finset (Fin N)) (v : L → 𝒳)
    (x : Fin N → 𝒳) :
    localQueryAnsReal L v x ≤ 1 := by
  dsimp [localQueryAnsReal]; split_ifs <;> norm_num

/-- Non-sensitive partial query indicator
$A^{(k)}_{\bar{\mathcal{L}}} =
\mathbbm{1}_{\{\mathbf{X}^{(k)}_{\bar{\mathcal{L}}} = v_{\bar{\mathcal{L}}}\}}$. -/
def localNonSensitiveAns [DecidableEq 𝒳] (L S : Finset (Fin N)) (v : L → 𝒳)
    (x : Fin N → 𝒳) : Bool :=
  decide ((nonSensitiveQueryLocs L S).restrict x = restrictRefNonSensitive L S v)

/-- Definitional unfolding of `localNonSensitiveAns`. -/
lemma localNonSensitiveAns_def [DecidableEq 𝒳] (L S : Finset (Fin N)) (v : L → 𝒳)
    (x : Fin N → 𝒳) :
    localNonSensitiveAns L S v x =
      decide ((nonSensitiveQueryLocs L S).restrict x = restrictRefNonSensitive L S v) := by rfl

/-- Overlap partial query indicator
$A^{(k)}_{\mathcal{L} \cap \mathcal{S}} =
\mathbbm{1}_{\{\mathbf{X}^{(k)}_{\mathcal{L} \cap \mathcal{S}} =
v_{\mathcal{L} \cap \mathcal{S}}\}}$. -/
def localOverlapAns [DecidableEq 𝒳] (L S : Finset (Fin N)) (v : L → 𝒳)
    (x : Fin N → 𝒳) : Bool :=
  decide ((overlapLocs L S).restrict x = restrictRefOverlap L S v)

/-- Definitional unfolding of `localOverlapAns`. -/
lemma localOverlapAns_def [DecidableEq 𝒳] (L S : Finset (Fin N)) (v : L → 𝒳)
    (x : Fin N → 𝒳) :
    localOverlapAns L S v x =
      decide ((overlapLocs L S).restrict x = restrictRefOverlap L S v) := by rfl

/-- Characterization of `localQueryAns L v x = true`. -/
@[simp] theorem localQueryAns_eq_true_iff [DecidableEq 𝒳] (L : Finset (Fin N)) (v : L → 𝒳)
    (x : Fin N → 𝒳) :
    localQueryAns L v x = true ↔ L.restrict x = v :=
  decide_eq_true_iff

/-- Characterization of `localNonSensitiveAns L S v x = true`. -/
@[simp] theorem localNonSensitiveAns_eq_true_iff [DecidableEq 𝒳] (L S : Finset (Fin N))
    (v : L → 𝒳) (x : Fin N → 𝒳) :
    localNonSensitiveAns L S v x = true ↔
      (nonSensitiveQueryLocs L S).restrict x = restrictRefNonSensitive L S v :=
  decide_eq_true_iff

/-- Characterization of `localOverlapAns L S v x = true`. -/
@[simp] theorem localOverlapAns_eq_true_iff [DecidableEq 𝒳] (L S : Finset (Fin N))
    (v : L → 𝒳) (x : Fin N → 𝒳) :
    localOverlapAns L S v x = true ↔
      (overlapLocs L S).restrict x = restrictRefOverlap L S v :=
  decide_eq_true_iff

/-- Factorization
$A^{(k)} = A^{(k)}_{\bar{\mathcal{L}}} \wedge A^{(k)}_{\mathcal{L} \cap \mathcal{S}}$. -/
theorem localQueryAns_eq_and [DecidableEq 𝒳] (L S : Finset (Fin N)) (v : L → 𝒳)
    (x : Fin N → 𝒳) :
    localQueryAns L v x = (localNonSensitiveAns L S v x && localOverlapAns L S v x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [localQueryAns_eq_true_iff, Bool.and_eq_true, localNonSensitiveAns_eq_true_iff,
    localOverlapAns_eq_true_iff]
  exact restrict_eq_iff_sdiff_and_inter L S v x

/-- Real-valued factorization
$A^{(k)} = A^{(k)}_{\bar{\mathcal{L}}} \cdot A^{(k)}_{\mathcal{L} \cap \mathcal{S}}$. -/
theorem localQueryAnsReal_eq_mul [DecidableEq 𝒳] (L S : Finset (Fin N)) (v : L → 𝒳)
    (x : Fin N → 𝒳) :
    localQueryAnsReal L v x =
      (if localNonSensitiveAns L S v x then (1 : ℝ) else 0) *
        (if localOverlapAns L S v x then (1 : ℝ) else 0) := by
  simp only [localQueryAnsReal, localQueryAns_eq_and L S v x]
  cases localNonSensitiveAns L S v x <;> cases localOverlapAns L S v x <;> simp

/-- `localQueryAnsNat` is bounded above by `1`. -/
lemma localQueryAnsNat_le_one [DecidableEq 𝒳] (L : Finset (Fin N)) (v : L → 𝒳)
    (x : Fin N → 𝒳) :
    localQueryAnsNat L v x ≤ 1 := by
  dsimp [localQueryAnsNat]; split_ifs <;> omega

/-- Aggregate true count query answer $A = \sum_{k=1}^K A^{(k)} \in \{0, \dots, K\}$. -/
def aggQueryAns [DecidableEq 𝒳] {K : ℕ} (L : Finset (Fin N)) (v : L → 𝒳)
    (X : Fin K → (Fin N → 𝒳)) : Fin (K + 1) :=
  ⟨∑ k : Fin K, localQueryAnsNat L v (X k), Nat.lt_succ_of_le <| by
    simpa using Finset.sum_le_card_nsmul Finset.univ
      (fun k : Fin K ↦ localQueryAnsNat L v (X k)) 1
      (fun k _ ↦ localQueryAnsNat_le_one L v (X k))⟩

/-- Value of `aggQueryAns` as a natural number. -/
@[simp] lemma val_aggQueryAns [DecidableEq 𝒳] {K : ℕ} (L : Finset (Fin N)) (v : L → 𝒳)
    (X : Fin K → (Fin N → 𝒳)) :
    (aggQueryAns L v X : ℕ) = ∑ k : Fin K, localQueryAnsNat L v (X k) := by rfl

end LocationSetup

/-! ### Marginal and Conditional Block Probabilities -/

section BlockProbabilities

variable {N : ℕ} {𝒳 : Type*}

/-- Marginal PMF $P_{\mathbf{X}_I}$ on coordinates $I \subseteq \{1,\dots,N\}$. -/
def marginalPMF (P : PMF (Fin N → 𝒳)) (I : Finset (Fin N)) : PMF (I → 𝒳) :=
  P.map I.restrict

/-- Definitional unfolding of `marginalPMF`. -/
lemma marginalPMF_def (P : PMF (Fin N → 𝒳)) (I : Finset (Fin N)) :
    marginalPMF P I = P.map I.restrict := by rfl

/-- Real-valued marginal block probability $P_{\mathbf{X}_I}(u)$. -/
def blockProb (P : PMF (Fin N → 𝒳)) (I : Finset (Fin N)) (u : I → 𝒳) : ℝ :=
  (marginalPMF P I u).toReal

/-- Definitional unfolding of `blockProb`. -/
lemma blockProb_def (P : PMF (Fin N → 𝒳)) (I : Finset (Fin N)) (u : I → 𝒳) :
    blockProb P I u = (marginalPMF P I u).toReal := by rfl

/-- `blockProb P I u` is nonnegative. -/
lemma blockProb_nonneg (P : PMF (Fin N → 𝒳)) (I : Finset (Fin N)) (u : I → 𝒳) :
    0 ≤ blockProb P I u :=
  ENNReal.toReal_nonneg

/-- `blockProb P I u` is at most `1`. -/
lemma blockProb_le_one (P : PMF (Fin N → 𝒳)) (I : Finset (Fin N)) (u : I → 𝒳) :
    blockProb P I u ≤ 1 :=
  ENNReal.toReal_mono ENNReal.one_ne_top ((marginalPMF P I).coe_le_one u)

/-- Sum of `blockProb P I u` over all `u` equals `1`. -/
lemma sum_blockProb [Fintype 𝒳] (P : PMF (Fin N → 𝒳)) (I : Finset (Fin N)) :
    ∑ u : I → 𝒳, blockProb P I u = 1 :=
  PMF.sum_toReal_eq_one (marginalPMF P I)

/-- Joint marginal PMF $P_{\mathbf{X}_I, \mathbf{X}_J}$ on coordinate blocks $I, J$. -/
def jointMarginalPMF (P : PMF (Fin N → 𝒳)) (I J : Finset (Fin N)) :
    PMF ((I → 𝒳) × (J → 𝒳)) :=
  P.map fun x ↦ (I.restrict x, J.restrict x)

/-- Definitional unfolding of `jointMarginalPMF`. -/
lemma jointMarginalPMF_def (P : PMF (Fin N → 𝒳)) (I J : Finset (Fin N)) :
    jointMarginalPMF P I J = P.map fun x ↦ (I.restrict x, J.restrict x) := by rfl

/-- Conditional probability $P_{\mathbf{X}_I \mid \mathbf{X}_J}(u \mid w)$, defined as
$P_{\mathbf{X}_I, \mathbf{X}_J}(u, w) / P_{\mathbf{X}_J}(w)$ (defaulting to `0` when
$P_{\mathbf{X}_J}(w) = 0$). -/
def condBlockProb (P : PMF (Fin N → 𝒳)) (I J : Finset (Fin N))
    (u : I → 𝒳) (w : J → 𝒳) : ℝ :=
  (jointMarginalPMF P I J (u, w)).toReal / blockProb P J w

/-- Definitional unfolding of `condBlockProb`. -/
lemma condBlockProb_def (P : PMF (Fin N → 𝒳)) (I J : Finset (Fin N))
    (u : I → 𝒳) (w : J → 𝒳) :
    condBlockProb P I J u w = (jointMarginalPMF P I J (u, w)).toReal / blockProb P J w := by rfl

/-- `condBlockProb` is nonnegative. -/
lemma condBlockProb_nonneg (P : PMF (Fin N → 𝒳)) (I J : Finset (Fin N))
    (u : I → 𝒳) (w : J → 𝒳) :
    0 ≤ condBlockProb P I J u w :=
  div_nonneg ENNReal.toReal_nonneg (blockProb_nonneg P J w)

/-- Overlap mismatch probability
$\mathcal{E} \triangleq \Pr(\mathbf{X}^{(k)}_{\mathcal{L} \cap \mathcal{S}} \neq
v_{\mathcal{L} \cap \mathcal{S}}) =
1 - P_{\mathbf{X}^{(k)}_{\mathcal{L} \cap \mathcal{S}}}(v_{\mathcal{L} \cap \mathcal{S}})$. -/
def overlapMismatchProb (P : PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳) : ℝ :=
  1 - blockProb P (overlapLocs L S) (restrictRefOverlap L S v)

/-- Definitional unfolding of `overlapMismatchProb`. -/
lemma overlapMismatchProb_def (P : PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳) :
    overlapMismatchProb P L S v =
      1 - blockProb P (overlapLocs L S) (restrictRefOverlap L S v) := by rfl

/-- `overlapMismatchProb` lies in `[0, 1]`. -/
lemma overlapMismatchProb_mem_Icc (P : PMF (Fin N → 𝒳)) (L S : Finset (Fin N))
    (v : L → 𝒳) :
    overlapMismatchProb P L S v ∈ Set.Icc (0 : ℝ) 1 := by
  rw [overlapMismatchProb_def, Set.mem_Icc]
  exact ⟨sub_nonneg.mpr (blockProb_le_one P _ _), sub_le_self _ (blockProb_nonneg P _ _)⟩

/-- Nonempty finset of supported realizations $w$ of $P_{\mathbf{X}_J}$. -/
def supportFinset [Fintype 𝒳] (P : PMF (Fin N → 𝒳)) (J : Finset (Fin N)) : Finset (J → 𝒳) := by
  classical
  exact Finset.univ.filter fun w ↦ marginalPMF P J w ≠ 0

/-- Membership in `supportFinset P J`. -/
@[simp] lemma mem_supportFinset_iff [Fintype 𝒳] (P : PMF (Fin N → 𝒳)) (J : Finset (Fin N))
    (w : J → 𝒳) :
    w ∈ supportFinset P J ↔ marginalPMF P J w ≠ 0 := by
  classical
  simp [supportFinset]

/-- `supportFinset P J` is always nonempty because every `PMF` has nonempty support. -/
lemma supportFinset_nonempty [Fintype 𝒳] (P : PMF (Fin N → 𝒳)) (J : Finset (Fin N)) :
    (supportFinset P J).Nonempty := by
  obtain ⟨w, hw⟩ := (marginalPMF P J).support_nonempty
  exact ⟨w, (mem_supportFinset_iff P J w).mpr ((marginalPMF P J).mem_support_iff w |>.mp hw)⟩

/-- Minimum conditional probability
$\min_{w : P_{\mathbf{X}_J}(w) > 0} P_{\mathbf{X}_I \mid \mathbf{X}_J}(u \mid w)$. -/
def minCondBlockProb [Fintype 𝒳] (P : PMF (Fin N → 𝒳)) (I J : Finset (Fin N))
    (u : I → 𝒳) : ℝ :=
  (supportFinset P J).inf' (supportFinset_nonempty P J) fun w ↦ condBlockProb P I J u w

/-- Definitional unfolding of `minCondBlockProb`. -/
lemma minCondBlockProb_def [Fintype 𝒳] (P : PMF (Fin N → 𝒳)) (I J : Finset (Fin N))
    (u : I → 𝒳) :
    minCondBlockProb P I J u =
      (supportFinset P J).inf' (supportFinset_nonempty P J)
        fun w ↦ condBlockProb P I J u w := by rfl

/-- `minCondBlockProb` is nonnegative. -/
lemma minCondBlockProb_nonneg [Fintype 𝒳] (P : PMF (Fin N → 𝒳)) (I J : Finset (Fin N))
    (u : I → 𝒳) :
    0 ≤ minCondBlockProb P I J u := by
  rw [minCondBlockProb_def, Finset.le_inf'_iff]
  exact fun w _ ↦ condBlockProb_nonneg P I J u w

/-- `minCondBlockProb` is bounded above by `condBlockProb P I J u w` for every supported `w`. -/
lemma minCondBlockProb_le_of_ne_zero [Fintype 𝒳] (P : PMF (Fin N → 𝒳)) (I J : Finset (Fin N))
    (u : I → 𝒳) {w : J → 𝒳} (hw : marginalPMF P J w ≠ 0) :
    minCondBlockProb P I J u ≤ condBlockProb P I J u w := by
  rw [minCondBlockProb_def]
  exact Finset.inf'_le _ ((mem_supportFinset_iff P J w).mpr hw)

/-- `0 ≤ minCondBlockProb / condBlockProb ≤ 1`. -/
lemma minCondBlockProb_div_mem_Icc [Fintype 𝒳] (P : PMF (Fin N → 𝒳)) (I J : Finset (Fin N))
    (u : I → 𝒳) (w : J → 𝒳) :
    minCondBlockProb P I J u / condBlockProb P I J u w ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (minCondBlockProb_nonneg P I J u) (condBlockProb_nonneg P I J u w), ?_⟩
  by_cases hc : condBlockProb P I J u w = 0
  · simp [hc]
  · have hpos : 0 < condBlockProb P I J u w :=
      lt_of_le_of_ne (condBlockProb_nonneg P I J u w) (Ne.symm hc)
    have hw : marginalPMF P J w ≠ 0 := by
      intro h0
      apply hc
      simp [condBlockProb_def, blockProb_def, h0]
    exact (div_le_one hpos).mpr (minCondBlockProb_le_of_ne_zero P I J u hw)

/-- Probability ratio
$R(\mathbf{X}_{\bar{\mathcal{L}}}, \mathbf{X}_{\mathcal{S}}) =
\min_w P_{\mathbf{X}_{\bar{\mathcal{L}}} \mid \mathbf{X}_{\mathcal{S}}}(x_{\bar{\mathcal{L}}}
\mid w) /
P_{\mathbf{X}_{\bar{\mathcal{L}}} \mid \mathbf{X}_{\mathcal{S}}}(x_{\bar{\mathcal{L}}}
\mid x_{\mathcal{S}})$. -/
def dependenceRatio [Fintype 𝒳] (P : PMF (Fin N → 𝒳)) (L S : Finset (Fin N))
    (xLBar : nonSensitiveQueryLocs L S → 𝒳) (xS : S → 𝒳) : ℝ :=
  minCondBlockProb P (nonSensitiveQueryLocs L S) S xLBar /
    condBlockProb P (nonSensitiveQueryLocs L S) S xLBar xS

/-- Definitional unfolding of `dependenceRatio`. -/
lemma dependenceRatio_def [Fintype 𝒳] (P : PMF (Fin N → 𝒳)) (L S : Finset (Fin N))
    (xLBar : nonSensitiveQueryLocs L S → 𝒳) (xS : S → 𝒳) :
    dependenceRatio P L S xLBar xS =
      minCondBlockProb P (nonSensitiveQueryLocs L S) S xLBar /
        condBlockProb P (nonSensitiveQueryLocs L S) S xLBar xS := by rfl

/-- `dependenceRatio` always lies in `[0, 1]`. -/
lemma dependenceRatio_mem_Icc [Fintype 𝒳] (P : PMF (Fin N → 𝒳)) (L S : Finset (Fin N))
    (xLBar : nonSensitiveQueryLocs L S → 𝒳) (xS : S → 𝒳) :
    dependenceRatio P L S xLBar xS ∈ Set.Icc (0 : ℝ) 1 :=
  minCondBlockProb_div_mem_Icc P (nonSensitiveQueryLocs L S) S xLBar xS

end BlockProbabilities

/-! ### Local Perturbation Mechanisms, Perfect Privacy, and Utility -/

section LocalMechanisms

variable {N : ℕ} {𝒳 : Type*}

/-- Construct a binary `DiscreteChannel (Fin N → 𝒳) Bool` from a release-one probability function
`μ : (Fin N → 𝒳) → ℝ` taking values in `[0, 1]`. -/
def bernoulliChannel (μ : (Fin N → 𝒳) → ℝ) (hμ : ∀ x, μ x ∈ Set.Icc (0 : ℝ) 1) :
    DiscreteChannel (Fin N → 𝒳) Bool :=
  fun x ↦ PMF.ofFintype (fun y : Bool ↦ ENNReal.ofReal (if y then μ x else 1 - μ x)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true,
      ← ENNReal.ofReal_add (hμ x).1 (sub_nonneg.mpr (hμ x).2), add_sub_cancel, ENNReal.ofReal_one])

/-- Pointwise evaluation of `bernoulliChannel`. -/
@[simp] lemma bernoulliChannel_apply (μ : (Fin N → 𝒳) → ℝ) (hμ : ∀ x, μ x ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin N → 𝒳) (y : Bool) :
    bernoulliChannel μ hμ x y = ENNReal.ofReal (if y then μ x else 1 - μ x) :=
  PMF.ofFintype_apply _ _

/-- Real-valued transition probability of `bernoulliChannel`. -/
lemma toReal_bernoulliChannel_apply (μ : (Fin N → 𝒳) → ℝ)
    (hμ : ∀ x, μ x ∈ Set.Icc (0 : ℝ) 1) (x : Fin N → 𝒳) (y : Bool) :
    (bernoulliChannel μ hμ x y).toReal = if y then μ x else 1 - μ x := by
  rw [bernoulliChannel_apply, ENNReal.toReal_ofReal]
  split_ifs
  · exact (hμ x).1
  · exact sub_nonneg.mpr (hμ x).2

/-- Perfect local privacy constraint: for a local channel `W : DiscreteChannel (Fin N → 𝒳) Bool`
under prior `P`, the released output `Y` is independent of the sensitive subsequence
$\mathbf{X}_{\mathcal{S}}$, expressed via joint factorization
$P_{Y, \mathbf{X}_{\mathcal{S}}}(y, x_{\mathcal{S}}) =
P_Y(y) P_{\mathbf{X}_{\mathcal{S}}}(x_{\mathcal{S}})$
for all $y \in \{\mathrm{false}, \mathrm{true}\}$ and all $x_{\mathcal{S}}$. -/
def IsLocallyPerfectlyPrivate (P : PMF (Fin N → 𝒳)) (S : Finset (Fin N))
    (W : DiscreteChannel (Fin N → 𝒳) Bool) : Prop :=
  ∀ (y : Bool) (xS : S → 𝒳),
    ((channelJointPMF P W).map (fun p ↦ (p.2, S.restrict p.1)) (y, xS)).toReal =
      (channelOutputPMF P W y).toReal * blockProb P S xS

/-- Definitional unfolding of `IsLocallyPerfectlyPrivate`. -/
lemma isLocallyPerfectlyPrivate_def (P : PMF (Fin N → 𝒳)) (S : Finset (Fin N))
    (W : DiscreteChannel (Fin N → 𝒳) Bool) :
    IsLocallyPerfectlyPrivate P S W =
      ∀ (y : Bool) (xS : S → 𝒳),
        ((channelJointPMF P W).map (fun p ↦ (p.2, S.restrict p.1)) (y, xS)).toReal =
          (channelOutputPMF P W y).toReal * blockProb P S xS := by rfl

/-- Release probability $\mu_1(\mathbf{X}^{(k)}, \mathcal{Q})$ of emitting $Y^{(k)} = 1$ under
local mechanism $\mathcal{M}_1^{(k)}$. -/
def localMech1Prob [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳)) (L S : Finset (Fin N))
    (v : L → 𝒳) (x : Fin N → 𝒳) : ℝ :=
  if (nonSensitiveQueryLocs L S).restrict x = restrictRefNonSensitive L S v ∧
      overlapMismatchProb P L S v ≤ 1 / 2 then
    dependenceRatio P L S ((nonSensitiveQueryLocs L S).restrict x) (S.restrict x)
  else
    0

/-- Definitional unfolding of `localMech1Prob`. -/
lemma localMech1Prob_def [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (x : Fin N → 𝒳) :
    localMech1Prob P L S v x =
      if (nonSensitiveQueryLocs L S).restrict x = restrictRefNonSensitive L S v ∧
          overlapMismatchProb P L S v ≤ 1 / 2 then
        dependenceRatio P L S ((nonSensitiveQueryLocs L S).restrict x) (S.restrict x)
      else 0 := by rfl

/-- Release probability $\mu_2(\mathbf{X}^{(k)}, \mathcal{Q})$ of emitting $Y^{(k)} = 1$ under
local mechanism $\mathcal{M}_2^{(k)}$. -/
def localMech2Prob [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳)) (L S : Finset (Fin N))
    (v : L → 𝒳) (x : Fin N → 𝒳) : ℝ :=
  if (nonSensitiveQueryLocs L S).restrict x = restrictRefNonSensitive L S v ∧
      overlapMismatchProb P L S v ≤ 1 / 2 then
    1
  else
    1 - dependenceRatio P L S ((nonSensitiveQueryLocs L S).restrict x) (S.restrict x)

/-- Definitional unfolding of `localMech2Prob`. -/
lemma localMech2Prob_def [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (x : Fin N → 𝒳) :
    localMech2Prob P L S v x =
      if (nonSensitiveQueryLocs L S).restrict x = restrictRefNonSensitive L S v ∧
          overlapMismatchProb P L S v ≤ 1 / 2 then
        1
      else 1 - dependenceRatio P L S
        ((nonSensitiveQueryLocs L S).restrict x) (S.restrict x) := by rfl

/-- `localMech1Prob` lies in `[0, 1]` for every sequence `x`. -/
lemma localMech1Prob_mem_Icc [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (x : Fin N → 𝒳) :
    localMech1Prob P L S v x ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp [localMech1Prob]
  split_ifs
  · exact dependenceRatio_mem_Icc P L S _ _
  · exact ⟨le_rfl, zero_le_one⟩

/-- `localMech2Prob` lies in `[0, 1]` for every sequence `x`. -/
lemma localMech2Prob_mem_Icc [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (x : Fin N → 𝒳) :
    localMech2Prob P L S v x ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp [localMech2Prob]
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · have hR := dependenceRatio_mem_Icc P L S ((nonSensitiveQueryLocs L S).restrict x) (S.restrict x)
    exact ⟨sub_nonneg.mpr hR.2, sub_le_self _ hR.1⟩

/-- Local privacy-protection mechanism $\mathcal{M}_1^{(k)}$ as a binary discrete channel. -/
def localMech1 [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳)) (L S : Finset (Fin N))
    (v : L → 𝒳) : DiscreteChannel (Fin N → 𝒳) Bool :=
  bernoulliChannel (localMech1Prob P L S v) (localMech1Prob_mem_Icc P L S v)

/-- Definitional unfolding of `localMech1`. -/
lemma localMech1_def [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳)) (L S : Finset (Fin N))
    (v : L → 𝒳) :
    localMech1 P L S v =
      bernoulliChannel (localMech1Prob P L S v) (localMech1Prob_mem_Icc P L S v) := by rfl

/-- Local privacy-protection mechanism $\mathcal{M}_2^{(k)}$ as a binary discrete channel. -/
def localMech2 [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳)) (L S : Finset (Fin N))
    (v : L → 𝒳) : DiscreteChannel (Fin N → 𝒳) Bool :=
  bernoulliChannel (localMech2Prob P L S v) (localMech2Prob_mem_Icc P L S v)

/-- Definitional unfolding of `localMech2`. -/
lemma localMech2_def [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳)) (L S : Finset (Fin N))
    (v : L → 𝒳) :
    localMech2 P L S v =
      bernoulliChannel (localMech2Prob P L S v) (localMech2Prob_mem_Icc P L S v) := by rfl

/-- Pointwise evaluation of `localMech1` at `y = true`. -/
@[simp] lemma toReal_localMech1_true [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (x : Fin N → 𝒳) :
    (localMech1 P L S v x true).toReal = localMech1Prob P L S v x := by
  simp [localMech1, (localMech1Prob_mem_Icc P L S v x).1]

/-- Pointwise evaluation of `localMech1` at `y = false`. -/
@[simp] lemma toReal_localMech1_false [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (x : Fin N → 𝒳) :
    (localMech1 P L S v x false).toReal = 1 - localMech1Prob P L S v x := by
  simp [localMech1, sub_nonneg.mpr (localMech1Prob_mem_Icc P L S v x).2]

/-- Pointwise evaluation of `localMech2` at `y = true`. -/
@[simp] lemma toReal_localMech2_true [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (x : Fin N → 𝒳) :
    (localMech2 P L S v x true).toReal = localMech2Prob P L S v x := by
  simp [localMech2, (localMech2Prob_mem_Icc P L S v x).1]

/-- Pointwise evaluation of `localMech2` at `y = false`. -/
@[simp] lemma toReal_localMech2_false [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (x : Fin N → 𝒳) :
    (localMech2 P L S v x false).toReal = 1 - localMech2Prob P L S v x := by
  simp [localMech2, sub_nonneg.mpr (localMech2Prob_mem_Icc P L S v x).2]

/-- Real-valued transition probability of `localMech1` for any `y : Bool`. -/
lemma toReal_localMech1_apply [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (x : Fin N → 𝒳) (y : Bool) :
    (localMech1 P L S v x y).toReal =
      if y then localMech1Prob P L S v x else 1 - localMech1Prob P L S v x := by
  cases y <;> simp

/-- Real-valued transition probability of `localMech2` for any `y : Bool`. -/
lemma toReal_localMech2_apply [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (x : Fin N → 𝒳) (y : Bool) :
    (localMech2 P L S v x y).toReal =
      if y then localMech2Prob P L S v x else 1 - localMech2Prob P L S v x := by
  cases y <;> simp

/-- Per-user error probability $P_e^{(k)} = \Pr(Y^{(k)} \neq A^{(k)})$. -/
def localErrorProb [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳)) (L : Finset (Fin N))
    (v : L → 𝒳) (W : DiscreteChannel (Fin N → 𝒳) Bool) : ℝ :=
  ∑ x : Fin N → 𝒳, (P x).toReal * (W x (!localQueryAns L v x)).toReal

/-- Definitional unfolding of `localErrorProb`. -/
lemma localErrorProb_def [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳)) (L : Finset (Fin N))
    (v : L → 𝒳) (W : DiscreteChannel (Fin N → 𝒳) Bool) :
    localErrorProb P L v W =
      ∑ x : Fin N → 𝒳, (P x).toReal * (W x (!localQueryAns L v x)).toReal := by rfl

/-- Expected Absolute Error $\mathrm{EAE} = \mathbb{E}[|Y - A|]$ for $K$ independent users with
priors `P : Fin K → PMF (Fin N → 𝒳)` and local mechanisms
`W : Fin K → DiscreteChannel (Fin N → 𝒳) Bool`, where $Y = \sum_{k=1}^K Y^{(k)}$ and
$A = \sum_{k=1}^K A^{(k)}$. -/
def localAggEAE [Fintype 𝒳] [DecidableEq 𝒳] {K : ℕ} (P : Fin K → PMF (Fin N → 𝒳))
    (L : Finset (Fin N)) (v : L → 𝒳) (W : Fin K → DiscreteChannel (Fin N → 𝒳) Bool) : ℝ :=
  ∑ X : Fin K → (Fin N → 𝒳), ∑ Y : Fin K → Bool,
    (prodPMF P X).toReal * (∏ k : Fin K, (W k (X k) (Y k)).toReal) *
      |(∑ k : Fin K, if Y k then (1 : ℝ) else 0) -
        (∑ k : Fin K, localQueryAnsReal L v (X k))|

/-- Definitional unfolding of `localAggEAE`. -/
lemma localAggEAE_def [Fintype 𝒳] [DecidableEq 𝒳] {K : ℕ} (P : Fin K → PMF (Fin N → 𝒳))
    (L : Finset (Fin N)) (v : L → 𝒳) (W : Fin K → DiscreteChannel (Fin N → 𝒳) Bool) :
    localAggEAE P L v W =
      ∑ X : Fin K → (Fin N → 𝒳), ∑ Y : Fin K → Bool,
        (prodPMF P X).toReal * (∏ k : Fin K, (W k (X k) (Y k)).toReal) *
          |(∑ k : Fin K, if Y k then (1 : ℝ) else 0) -
            (∑ k : Fin K, localQueryAnsReal L v (X k))| := by rfl

end LocalMechanisms

/-! ### Centralized Perturbation Mechanism, Privacy, and Utility -/

section CentralizedMechanism

variable {K N : ℕ} {𝒳 : Type*}

/-- Sensitive data matrix
$\mathbf{X}_{\mathcal{S}} =
(\mathbf{X}_{\mathcal{S}}^{(1)}, \dots, \mathbf{X}_{\mathcal{S}}^{(K)})$. -/
def sensitiveMatrix (S : Finset (Fin N)) (X : Fin K → (Fin N → 𝒳)) :
    Fin K → (S → 𝒳) :=
  fun k ↦ S.restrict (X k)

/-- Definitional unfolding of `sensitiveMatrix`. -/
lemma sensitiveMatrix_def (S : Finset (Fin N)) (X : Fin K → (Fin N → 𝒳)) :
    sensitiveMatrix S X = fun k ↦ S.restrict (X k) := by rfl

/-- Joint product distribution of the $K$-user genomic dataset. -/
def datasetPMF [Fintype 𝒳] (P : Fin K → PMF (Fin N → 𝒳)) : PMF (Fin K → (Fin N → 𝒳)) :=
  prodPMF P

/-- Definitional unfolding of `datasetPMF`. -/
lemma datasetPMF_def [Fintype 𝒳] (P : Fin K → PMF (Fin N → 𝒳)) :
    datasetPMF P = prodPMF P := by rfl

/-- Marginal PMF $P_A$ of the true aggregate count $A \in \{0, \dots, K\}$. -/
def aggAnsPMF [Fintype 𝒳] [DecidableEq 𝒳] (P : Fin K → PMF (Fin N → 𝒳))
    (L : Finset (Fin N)) (v : L → 𝒳) : PMF (Fin (K + 1)) :=
  (datasetPMF P).map (aggQueryAns L v)

/-- Definitional unfolding of `aggAnsPMF`. -/
lemma aggAnsPMF_def [Fintype 𝒳] [DecidableEq 𝒳] (P : Fin K → PMF (Fin N → 𝒳))
    (L : Finset (Fin N)) (v : L → 𝒳) :
    aggAnsPMF P L v = (datasetPMF P).map (aggQueryAns L v) := by rfl

/-- Marginal PMF $P_{\mathbf{X}_{\mathcal{S}}}$ of the sensitive data matrix. -/
def sensitiveMatrixPMF [Fintype 𝒳] (P : Fin K → PMF (Fin N → 𝒳)) (S : Finset (Fin N)) :
    PMF (Fin K → (S → 𝒳)) :=
  (datasetPMF P).map (sensitiveMatrix S)

/-- Definitional unfolding of `sensitiveMatrixPMF`. -/
lemma sensitiveMatrixPMF_def [Fintype 𝒳] (P : Fin K → PMF (Fin N → 𝒳)) (S : Finset (Fin N)) :
    sensitiveMatrixPMF P S = (datasetPMF P).map (sensitiveMatrix S) := by rfl

/-- Joint PMF $P_{A, \mathbf{X}_{\mathcal{S}}}$ of the true aggregate count and sensitive matrix. -/
def aggSensitiveJointPMF [Fintype 𝒳] [DecidableEq 𝒳] (P : Fin K → PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) :
    PMF (Fin (K + 1) × (Fin K → (S → 𝒳))) :=
  (datasetPMF P).map fun X ↦ (aggQueryAns L v X, sensitiveMatrix S X)

/-- Definitional unfolding of `aggSensitiveJointPMF`. -/
lemma aggSensitiveJointPMF_def [Fintype 𝒳] [DecidableEq 𝒳] (P : Fin K → PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) :
    aggSensitiveJointPMF P L S v =
      (datasetPMF P).map fun X ↦ (aggQueryAns L v X, sensitiveMatrix S X) := by rfl

/-- Conditional probability $P_{A \mid \mathbf{X}_{\mathcal{S}}}(a \mid x_{\mathcal{S}})$. -/
def centralCondProb [Fintype 𝒳] [DecidableEq 𝒳] (P : Fin K → PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (a : Fin (K + 1)) (xS : Fin K → (S → 𝒳)) : ℝ :=
  (aggSensitiveJointPMF P L S v (a, xS)).toReal / (sensitiveMatrixPMF P S xS).toReal

/-- Definitional unfolding of `centralCondProb`. -/
lemma centralCondProb_def [Fintype 𝒳] [DecidableEq 𝒳] (P : Fin K → PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (a : Fin (K + 1)) (xS : Fin K → (S → 𝒳)) :
    centralCondProb P L S v a xS =
      (aggSensitiveJointPMF P L S v (a, xS)).toReal / (sensitiveMatrixPMF P S xS).toReal := by rfl

/-- Nonempty finset of supported realizations $w$ of $P_{\mathbf{X}_{\mathcal{S}}}$. -/
def centralSupportFinset [Fintype 𝒳] (P : Fin K → PMF (Fin N → 𝒳)) (S : Finset (Fin N)) :
    Finset (Fin K → (S → 𝒳)) := by
  classical
  exact Finset.univ.filter fun w ↦ sensitiveMatrixPMF P S w ≠ 0

/-- Membership in `centralSupportFinset P S`. -/
@[simp] lemma mem_centralSupportFinset_iff [Fintype 𝒳] (P : Fin K → PMF (Fin N → 𝒳))
    (S : Finset (Fin N)) (w : Fin K → (S → 𝒳)) :
    w ∈ centralSupportFinset P S ↔ sensitiveMatrixPMF P S w ≠ 0 := by
  classical
  simp [centralSupportFinset]

/-- `centralSupportFinset P S` is nonempty. -/
lemma centralSupportFinset_nonempty [Fintype 𝒳] (P : Fin K → PMF (Fin N → 𝒳))
    (S : Finset (Fin N)) :
    (centralSupportFinset P S).Nonempty := by
  obtain ⟨w, hw⟩ := (sensitiveMatrixPMF P S).support_nonempty
  exact ⟨w, (mem_centralSupportFinset_iff P S w).mpr
    ((sensitiveMatrixPMF P S).mem_support_iff w |>.mp hw)⟩

/-- Minimum conditional probability
$\min_{w : P_{\mathbf{X}_{\mathcal{S}}}(w) > 0} P_{A \mid \mathbf{X}_{\mathcal{S}}}(a \mid w)$. -/
def centralMinCondProb [Fintype 𝒳] [DecidableEq 𝒳] (P : Fin K → PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (a : Fin (K + 1)) : ℝ :=
  (centralSupportFinset P S).inf' (centralSupportFinset_nonempty P S) fun w ↦
    centralCondProb P L S v a w

/-- Definitional unfolding of `centralMinCondProb`. -/
lemma centralMinCondProb_def [Fintype 𝒳] [DecidableEq 𝒳] (P : Fin K → PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (a : Fin (K + 1)) :
    centralMinCondProb P L S v a =
      (centralSupportFinset P S).inf' (centralSupportFinset_nonempty P S) fun w ↦
        centralCondProb P L S v a w := by rfl

/-- `centralCondProb` is nonnegative. -/
lemma centralCondProb_nonneg [Fintype 𝒳] [DecidableEq 𝒳] (P : Fin K → PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (a : Fin (K + 1)) (xS : Fin K → (S → 𝒳)) :
    0 ≤ centralCondProb P L S v a xS :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- `centralMinCondProb` is nonnegative. -/
lemma centralMinCondProb_nonneg [Fintype 𝒳] [DecidableEq 𝒳] (P : Fin K → PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (a : Fin (K + 1)) :
    0 ≤ centralMinCondProb P L S v a := by
  rw [centralMinCondProb, Finset.le_inf'_iff]
  exact fun w _ ↦ centralCondProb_nonneg P L S v a w

/-- `centralMinCondProb` is bounded above by `centralCondProb` on the support. -/
lemma centralMinCondProb_le_of_ne_zero [Fintype 𝒳] [DecidableEq 𝒳] (P : Fin K → PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (a : Fin (K + 1)) {w : Fin K → (S → 𝒳)}
    (hw : sensitiveMatrixPMF P S w ≠ 0) :
    centralMinCondProb P L S v a ≤ centralCondProb P L S v a w :=
  Finset.inf'_le _ ((mem_centralSupportFinset_iff P S w).mpr hw)

/-- Centralized dependence ratio
$R_c = \min_w P_{A \mid \mathbf{X}_{\mathcal{S}}}(a \mid w) /
P_{A \mid \mathbf{X}_{\mathcal{S}}}(a \mid x_{\mathcal{S}}) \in [0, 1]$. -/
def centralDependenceRatio [Fintype 𝒳] [DecidableEq 𝒳] (P : Fin K → PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (a : Fin (K + 1)) (xS : Fin K → (S → 𝒳)) : ℝ :=
  centralMinCondProb P L S v a / centralCondProb P L S v a xS

/-- Definitional unfolding of `centralDependenceRatio`. -/
lemma centralDependenceRatio_def [Fintype 𝒳] [DecidableEq 𝒳] (P : Fin K → PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (a : Fin (K + 1)) (xS : Fin K → (S → 𝒳)) :
    centralDependenceRatio P L S v a xS =
      centralMinCondProb P L S v a / centralCondProb P L S v a xS := by rfl

/-- `centralDependenceRatio` lies in `[0, 1]`. -/
lemma centralDependenceRatio_mem_Icc [Fintype 𝒳] [DecidableEq 𝒳] (P : Fin K → PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (a : Fin (K + 1)) (xS : Fin K → (S → 𝒳)) :
    centralDependenceRatio P L S v a xS ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (centralMinCondProb_nonneg P L S v a)
    (centralCondProb_nonneg P L S v a xS), ?_⟩
  by_cases hc : centralCondProb P L S v a xS = 0
  · simp [centralDependenceRatio, hc]
  · have hpos : 0 < centralCondProb P L S v a xS :=
      lt_of_le_of_ne (centralCondProb_nonneg P L S v a xS) (Ne.symm hc)
    have hw : sensitiveMatrixPMF P S xS ≠ 0 := by
      intro h0
      apply hc
      simp [centralCondProb, h0]
    exact (div_le_one hpos).mpr (centralMinCondProb_le_of_ne_zero P L S v a hw)

/-- Transition probability $\mu_3(y \mid a, x_{\mathcal{S}})$ of the centralized mechanism. -/
def centralMechProb [Fintype 𝒳] [DecidableEq 𝒳] (P : Fin K → PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (a : Fin (K + 1)) (xS : Fin K → (S → 𝒳))
    (y : Fin (K + 1)) : ℝ :=
  let pA := (aggAnsPMF P L v y).toReal
  let r := centralDependenceRatio P L S v a xS
  if y = a then pA + (1 - pA) * r else pA * (1 - r)

/-- Definitional unfolding of `centralMechProb`. -/
lemma centralMechProb_def [Fintype 𝒳] [DecidableEq 𝒳] (P : Fin K → PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (a : Fin (K + 1)) (xS : Fin K → (S → 𝒳))
    (y : Fin (K + 1)) :
    centralMechProb P L S v a xS y =
      if y = a then
        (aggAnsPMF P L v y).toReal +
          (1 - (aggAnsPMF P L v y).toReal) * centralDependenceRatio P L S v a xS
      else
        (aggAnsPMF P L v y).toReal * (1 - centralDependenceRatio P L S v a xS) := by rfl

/-- `centralMechProb` is nonnegative for all `a, xS, y`. -/
lemma centralMechProb_nonneg [Fintype 𝒳] [DecidableEq 𝒳] (P : Fin K → PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (a : Fin (K + 1)) (xS : Fin K → (S → 𝒳))
    (y : Fin (K + 1)) :
    0 ≤ centralMechProb P L S v a xS y := by
  dsimp [centralMechProb]
  have hp0 : 0 ≤ (aggAnsPMF P L v y).toReal := ENNReal.toReal_nonneg
  have hp1 : (aggAnsPMF P L v y).toReal ≤ 1 :=
    ENNReal.toReal_mono ENNReal.one_ne_top ((aggAnsPMF P L v).coe_le_one y)
  have hr := centralDependenceRatio_mem_Icc P L S v a xS
  split_ifs
  · exact add_nonneg hp0 (mul_nonneg (sub_nonneg.mpr hp1) hr.1)
  · exact mul_nonneg hp0 (sub_nonneg.mpr hr.2)

/-- Transition probabilities `centralMechProb P L S v a xS` sum to `1` over `y`. -/
lemma sum_centralMechProb [Fintype 𝒳] [DecidableEq 𝒳] (P : Fin K → PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (a : Fin (K + 1)) (xS : Fin K → (S → 𝒳)) :
    ∑ y : Fin (K + 1), centralMechProb P L S v a xS y = 1 := by
  have hsum_pA : ∑ y : Fin (K + 1), (aggAnsPMF P L v y).toReal = 1 :=
    PMF.sum_toReal_eq_one (aggAnsPMF P L v)
  have hterm : ∀ y : Fin (K + 1),
      centralMechProb P L S v a xS y =
        (aggAnsPMF P L v y).toReal +
          centralDependenceRatio P L S v a xS *
            ((if y = a then (1 : ℝ) else 0) - (aggAnsPMF P L v y).toReal) := fun y ↦ by
    dsimp [centralMechProb]
    split_ifs with hya <;> ring
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hsum_pA, sub_self, mul_zero, add_zero]

/-- Centralized privacy-protection mechanism $\mu_3$ as a discrete channel from datasets
$D \in (\mathrm{Fin}\,N \to \mathcal{X})^K$ to perturbed counts $Y \in \mathrm{Fin}(K + 1)$. -/
def centralMech [Fintype 𝒳] [DecidableEq 𝒳] (P : Fin K → PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) :
    DiscreteChannel (Fin K → (Fin N → 𝒳)) (Fin (K + 1)) :=
  fun X ↦ PMF.ofFintype
    (fun y ↦ ENNReal.ofReal (centralMechProb P L S v (aggQueryAns L v X) (sensitiveMatrix S X) y))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ centralMechProb_nonneg P L S v _ _ y,
        sum_centralMechProb, ENNReal.ofReal_one])

/-- Definitional unfolding of `centralMech`. -/
lemma centralMech_def [Fintype 𝒳] [DecidableEq 𝒳] (P : Fin K → PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) :
    centralMech P L S v = fun X ↦ PMF.ofFintype
      (fun y ↦
        ENNReal.ofReal (centralMechProb P L S v (aggQueryAns L v X) (sensitiveMatrix S X) y))
      (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ centralMechProb_nonneg P L S v _ _ y,
          sum_centralMechProb, ENNReal.ofReal_one]) := by rfl

/-- Real-valued transition probability of `centralMech`. -/
@[simp] lemma toReal_centralMech_apply [Fintype 𝒳] [DecidableEq 𝒳] (P : Fin K → PMF (Fin N → 𝒳))
    (L S : Finset (Fin N)) (v : L → 𝒳) (X : Fin K → (Fin N → 𝒳)) (y : Fin (K + 1)) :
    (centralMech P L S v X y).toReal =
      centralMechProb P L S v (aggQueryAns L v X) (sensitiveMatrix S X) y := by
  rw [centralMech, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (centralMechProb_nonneg P L S v _ _ y)]

/-- Centralized perfect privacy constraint: output $Y$ is independent of the entire sensitive
matrix $\mathbf{X}_{\mathcal{S}}$, i.e.,
$P_{Y, \mathbf{X}_{\mathcal{S}}}(y, x_{\mathcal{S}}) =
P_Y(y) P_{\mathbf{X}_{\mathcal{S}}}(x_{\mathcal{S}})$
for all $y$ and $x_{\mathcal{S}}$. -/
def IsCentrallyPerfectlyPrivate [Fintype 𝒳] (P : Fin K → PMF (Fin N → 𝒳))
    (S : Finset (Fin N)) (W : DiscreteChannel (Fin K → (Fin N → 𝒳)) (Fin (K + 1))) : Prop :=
  ∀ (y : Fin (K + 1)) (xS : Fin K → (S → 𝒳)),
    ((channelJointPMF (datasetPMF P) W).map (fun p ↦ (p.2, sensitiveMatrix S p.1)) (y, xS)).toReal =
      (channelOutputPMF (datasetPMF P) W y).toReal * (sensitiveMatrixPMF P S xS).toReal

/-- Definitional unfolding of `IsCentrallyPerfectlyPrivate`. -/
lemma isCentrallyPerfectlyPrivate_def [Fintype 𝒳] (P : Fin K → PMF (Fin N → 𝒳))
    (S : Finset (Fin N)) (W : DiscreteChannel (Fin K → (Fin N → 𝒳)) (Fin (K + 1))) :
    IsCentrallyPerfectlyPrivate P S W =
      ∀ (y : Fin (K + 1)) (xS : Fin K → (S → 𝒳)),
        ((channelJointPMF (datasetPMF P) W).map
          (fun p ↦ (p.2, sensitiveMatrix S p.1)) (y, xS)).toReal =
          (channelOutputPMF (datasetPMF P) W y).toReal *
            (sensitiveMatrixPMF P S xS).toReal := by rfl

/-- Per-user centralized perfect privacy constraint: output $Y$ is independent of each user's
sensitive sequence $\mathbf{X}_{\mathcal{S}}^{(k)}$ for every $k \in \mathrm{Fin}\,K$. -/
def IsCentrallyPerUserPrivate [Fintype 𝒳] (P : Fin K → PMF (Fin N → 𝒳))
    (S : Finset (Fin N)) (W : DiscreteChannel (Fin K → (Fin N → 𝒳)) (Fin (K + 1))) : Prop :=
  ∀ (k : Fin K) (y : Fin (K + 1)) (xS : S → 𝒳),
    ((channelJointPMF (datasetPMF P) W).map
      (fun p ↦ (p.2, S.restrict (p.1 k))) (y, xS)).toReal =
      (channelOutputPMF (datasetPMF P) W y).toReal * blockProb (P k) S xS

/-- Definitional unfolding of `IsCentrallyPerUserPrivate`. -/
lemma isCentrallyPerUserPrivate_def [Fintype 𝒳] (P : Fin K → PMF (Fin N → 𝒳))
    (S : Finset (Fin N)) (W : DiscreteChannel (Fin K → (Fin N → 𝒳)) (Fin (K + 1))) :
    IsCentrallyPerUserPrivate P S W =
      ∀ (k : Fin K) (y : Fin (K + 1)) (xS : S → 𝒳),
        ((channelJointPMF (datasetPMF P) W).map
          (fun p ↦ (p.2, S.restrict (p.1 k))) (y, xS)).toReal =
          (channelOutputPMF (datasetPMF P) W y).toReal * blockProb (P k) S xS := by rfl

/-- Expected Absolute Error $\mathbb{E}[|Y - A|]$ of a centralized mechanism `W`. -/
def centralEAE [Fintype 𝒳] [DecidableEq 𝒳] (P : Fin K → PMF (Fin N → 𝒳)) (L : Finset (Fin N))
    (v : L → 𝒳) (W : DiscreteChannel (Fin K → (Fin N → 𝒳)) (Fin (K + 1))) : ℝ :=
  ∑ X : Fin K → (Fin N → 𝒳), ∑ y : Fin (K + 1),
    (datasetPMF P X).toReal * (W X y).toReal *
      |(y : ℝ) - (aggQueryAns L v X : ℝ)|

/-- Definitional unfolding of `centralEAE`. -/
lemma centralEAE_def [Fintype 𝒳] [DecidableEq 𝒳] (P : Fin K → PMF (Fin N → 𝒳))
    (L : Finset (Fin N)) (v : L → 𝒳)
    (W : DiscreteChannel (Fin K → (Fin N → 𝒳)) (Fin (K + 1))) :
    centralEAE P L v W =
      ∑ X : Fin K → (Fin N → 𝒳), ∑ y : Fin (K + 1),
        (datasetPMF P X).toReal * (W X y).toReal *
          |(y : ℝ) - (aggQueryAns L v X : ℝ)| := by rfl

end CentralizedMechanism

end
end Papers.arxiv_2202_01806
end
