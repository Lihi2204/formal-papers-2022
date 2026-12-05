module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shane Chern, Zhitai Li, Dennis Stanton,
   Ting Xue, Ae Ja Yee, "The Ariki--Koike algebras and Rogers--Ramanujan type partitions",
   arXiv:2209.07713, https://arxiv.org/abs/2209.07713, DOI:
   https://doi.org/10.1007/s10801-024-01340-z. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Partition.MultiPartition
public import PaperLib.Combinatorics.Young.RowLens
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Nat

/-!
# Restricted Multipartitions, Node Residues, and Ariki--Koike Combinatorial Sets

This module formalizes the foundational partition, multipartition, and residue definitions for
Chern--Li--Stanton--Xue--Yee, *The Ariki--Koike algebras and Rogers--Ramanujan type partitions*
(`arXiv:2209.07713`) on canonical `YoungDiagram` and `MultiPartition` carriers under standard
Lean axioms.

## Main declarations

- `diagLength`: length $\ell(\mu)$ of a Young diagram (number of positive rows), together with
  conjugate, row-vanishing, and cell-sum APIs.
- `IsERestricted`, `IsStrictDiagram`: $e$-restricted diagrams ($\mu_i - \mu_{i+1} < e$) and
  strict diagrams (distinct positive row lengths), equivalence with part-multiplicity bounds in
  the conjugate diagram, and conjugacy duality at $e = 2$.
- `IsETRestricted`, `IsStrictMultiRestricted`, `conjMulti`: $(e, \mathbf{t})$-restricted
  $m$-multipartitions, componentwise conjugation involution, and equivalence between
  $(2, \mathbf{t})$-restricted multipartitions and conjugate strict $\mathbf{t}$-restricted
  multipartitions.
- `cellResidue`, `multiNodeResidue`, `singleResidueCount`, `residueCount`, `singleTwoResidue`,
  `twoResidue`: $p$-residues of diagram and multipartition nodes, residue-count statistics $C_r$,
  and the $2$-residue difference statistic $\omega = C_0 - C_1$, with shift negation, conjugation
  invariance, and mod-$2$ parity congruence $\omega(\boldsymbol{\pi}) \equiv |\boldsymbol{\pi}|
  \pmod{2}$.
- `arikiShift`, `youngDiagramsOfCard`, `multiPartitionsOfSize`, `lambdaSet`, `lambdaResidueSet`,
  `etLambdaSet`, `etLambdaResidueSet`: the Ariki--Mathas shift sequence
  $t_1 = \cdots = t_a = 0$, $t_{a+1} = \cdots = t_m = 1$, finite sets $\Lambda^{a,m}(n)$ and
  $\Lambda_\omega^{a,m}(n)$ in both conjugate-strict and $(2, \mathbf{t})$-restricted
  realizations, cardinality bijections, parity vanishing, fiberwise decompositions,
  $\Lambda^{0,m}(n) = \Lambda^{m,m}(n)$, and $|\Lambda^{1,1}(n)| = |\mathcal{D}(n)|$.

## Source correspondence

- `main.tex` Section 2.1 (`lines 257–393`), including Figure 1, Figure 2, Definition 2.1, and
  Definition 2.2.
- `main.tex` Section 3 introduction (`lines 500–546`), including
  `\eqref{eq:t-def}`, $\Lambda^{a,m}(n)$, $\omega(\pi)$, and $\Lambda_\omega^{a,m}(n)$.
- `main.tex` Section 5 introduction (`lines 1168–1177`), including
  $\Lambda^{0,m}(n) = \Lambda^{m,m}(n)$ and $|\Lambda^{1,1}(n)|$ counting distinct partitions.
-/

public section

namespace Papers.arxiv_2209_07713

open scoped BigOperators

/-! ### Young Diagram Length and Row-Sum Structure -/

/-- The length $\ell(\mu)$ of a Young diagram $\mu$, i.e., its number of positive rows
(`μ.colLen 0`). -/
def diagLength (μ : YoungDiagram) : ℕ := μ.colLen 0

/-- Definitional equality for `diagLength`. -/
theorem diagLength_def (μ : YoungDiagram) : diagLength μ = μ.colLen 0 := by rfl

/-- The length of a Young diagram equals the length of its list of positive row lengths. -/
theorem diagLength_eq_length_rowLens (μ : YoungDiagram) : diagLength μ = μ.rowLens.length :=
  μ.length_rowLens.symm

/-- The empty Young diagram has length $0$. -/
@[simp, grind =]
theorem diagLength_bot : diagLength ⊥ = 0 := YoungDiagram.colLen_bot 0

/-- The length of the conjugate Young diagram $\mu^{\mathsf{t}}$ equals $\mu.\mathrm{rowLen}\,0$. -/
@[simp, grind =]
theorem diagLength_transpose (μ : YoungDiagram) : diagLength μ.transpose = μ.rowLen 0 :=
  μ.colLen_transpose 0

/-- The first row length of $\mu^{\mathsf{t}}$ equals $\ell(\mu)$. -/
theorem rowLen_zero_transpose (μ : YoungDiagram) : μ.transpose.rowLen 0 = diagLength μ :=
  μ.rowLen_transpose 0

/-- Row $i$ of $\mu$ is positive if and only if $i < \ell(\mu)$. -/
@[simp, grind =]
theorem lt_diagLength_iff_rowLen_pos {μ : YoungDiagram} {i : ℕ} :
    i < diagLength μ ↔ 0 < μ.rowLen i := by
  rw [diagLength_def, ← μ.mem_iff_lt_colLen, μ.mem_iff_lt_rowLen]

/-- We have $\ell(\mu) \le i$ if and only if the $i$-th row of $\mu$ has length $0$. -/
@[simp, grind =]
theorem diagLength_le_iff_rowLen_eq_zero {μ : YoungDiagram} {i : ℕ} :
    diagLength μ ≤ i ↔ μ.rowLen i = 0 := by
  rw [← not_lt, lt_diagLength_iff_rowLen_pos, Nat.pos_iff_ne_zero, not_not]

/-- Row $i$ of $\mu$ has length $0$ if and only if $\ell(\mu) \le i$. -/
theorem rowLen_eq_zero_iff {μ : YoungDiagram} {i : ℕ} : μ.rowLen i = 0 ↔ diagLength μ ≤ i :=
  diagLength_le_iff_rowLen_eq_zero.symm

/-- A Young diagram has length $0$ if and only if it is empty. -/
@[simp, grind =]
theorem diagLength_eq_zero_iff {μ : YoungDiagram} : diagLength μ = 0 ↔ μ = ⊥ := by
  refine ⟨fun h ↦ YoungDiagram.rowLen_injective ?_, ?_⟩
  · funext i
    rw [YoungDiagram.rowLen_bot]
    exact rowLen_eq_zero_iff.mpr (by omega)
  · rintro rfl
    exact diagLength_bot

/-- The size $|\mu|$ equals the sum of its positive row lengths $\sum_{i=0}^{\ell(\mu)-1} \mu_i$. -/
theorem card_eq_sum_rowLen (μ : YoungDiagram) :
    μ.card = ∑ i ∈ Finset.range (diagLength μ), μ.rowLen i :=
  μ.card_eq_sum_range_rowLen le_rfl

/-- Summing a function over all cells of $\mu$ decomposes into summing over rows
$0 \le i < \ell(\mu)$ and columns $0 \le j < \mu_i$. -/
theorem sum_cells_eq_sum_diagLength {M : Type*} [AddCommMonoid M] (μ : YoungDiagram)
    (f : ℕ × ℕ → M) :
    ∑ c ∈ μ.cells, f c =
      ∑ i ∈ Finset.range (diagLength μ), ∑ j ∈ Finset.range (μ.rowLen i), f (i, j) := by
  have hcells : μ.cells =
      ((Finset.range (diagLength μ)).sigma fun i ↦ Finset.range (μ.rowLen i)).map
        ⟨fun x ↦ (x.1, x.2), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl⟩ := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, Finset.mem_map, Finset.mem_sigma, Finset.mem_range]
    refine ⟨fun hij ↦ ⟨⟨i, j⟩, ⟨?_, μ.mem_iff_lt_rowLen.mp hij⟩, rfl⟩, ?_⟩
    · exact lt_diagLength_iff_rowLen_pos.mpr (Nat.zero_lt_of_lt (μ.mem_iff_lt_rowLen.mp hij))
    · rintro ⟨⟨_, _⟩, ⟨_, hj⟩, h⟩
      cases h
      exact μ.mem_iff_lt_rowLen.mpr hj
  rw [hcells, Finset.sum_map, Finset.sum_sigma]
  rfl

/-- Length of `YoungDiagram.ofRowLensFin` when all specified rows are positive. -/
theorem diagLength_ofRowLensFin_of_pos {n : ℕ} (f : Fin n → ℕ) (hf : Antitone f)
    (hpos : ∀ i : Fin n, 0 < f i) :
    diagLength (YoungDiagram.ofRowLensFin f hf) = n := by
  rw [diagLength_def, YoungDiagram.colLen_ofRowLensFin,
    Finset.filter_eq_self.mpr fun i _ ↦ hpos i]
  simp

/-! ### $e$-Restricted Diagrams and Strict Diagrams -/

/-- A Young diagram $\mu$ is $e$-restricted if $e > 0$ and consecutive row lengths satisfy
$\mu_i - \mu_{i+1} < e$ for all $i \ge 0$. -/
def IsERestricted (e : ℕ) (μ : YoungDiagram) : Prop :=
  0 < e ∧ ∀ i : ℕ, μ.rowLen i - μ.rowLen (i + 1) < e

/-- Definitional characterization of `IsERestricted`. -/
theorem isERestricted_def (e : ℕ) (μ : YoungDiagram) :
    IsERestricted e μ ↔ 0 < e ∧ ∀ i : ℕ, μ.rowLen i - μ.rowLen (i + 1) < e := by rfl

/-- Simplification equivalence for `IsERestricted`. -/
@[simp, grind =]
theorem isERestricted_iff {e : ℕ} {μ : YoungDiagram} :
    IsERestricted e μ ↔ 0 < e ∧ ∀ i : ℕ, μ.rowLen i - μ.rowLen (i + 1) < e := by rfl

/-- Checking the $e$-restricted condition over all $i \in \mathbb{N}$ is equivalent to checking
only rows $i < \ell(\mu)$ with $\mu_{\ell(\mu)} = 0$. -/
theorem isERestricted_iff_lt_diagLength {e : ℕ} {μ : YoungDiagram} :
    IsERestricted e μ ↔ 0 < e ∧ ∀ i < diagLength μ, μ.rowLen i - μ.rowLen (i + 1) < e := by
  rw [isERestricted_iff]
  refine and_congr_right fun he ↦ ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
  by_cases hi : i < diagLength μ
  · exact h i hi
  · have hzero : μ.rowLen i = 0 := rowLen_eq_zero_iff.mpr (Nat.not_lt.mp hi)
    omega

/-- Constructive decidability of `IsERestricted`. -/
instance instDecidableIsERestricted (e : ℕ) (μ : YoungDiagram) : Decidable (IsERestricted e μ) :=
  decidable_of_iff (0 < e ∧ ∀ i < diagLength μ, μ.rowLen i - μ.rowLen (i + 1) < e)
    isERestricted_iff_lt_diagLength.symm

/-- The empty diagram is $e$-restricted if and only if $0 < e$. -/
theorem isERestricted_bot {e : ℕ} : IsERestricted e ⊥ ↔ 0 < e := by simp [YoungDiagram.rowLen_bot]

/-- For every $i \ge 0$, the multiplicity of part $i + 1$ in $\mu^{\mathsf{t}}$ equals the row
difference $\mu_i - \mu_{i+1}$. -/
theorem count_transpose_rowLens_succ (μ : YoungDiagram) (i : ℕ) :
    ((μ.transpose.rowLens : Multiset ℕ).count (i + 1)) = μ.rowLen i - μ.rowLen (i + 1) := by
  let n : ℕ := max (μ.colLen 0) (i + 2)
  have hμ : μ.colLen 0 ≤ n := le_max_left _ _
  have hin : i + 1 < n := lt_of_lt_of_le (Nat.lt_succ_self (i + 1)) (le_max_right _ _)
  let f : Fin n → ℕ := fun k ↦ μ.rowLen k
  have hf : Antitone f := fun _ _ h ↦ μ.rowLen_anti _ _ h
  have heq : YoungDiagram.ofRowLensFin f hf = μ := YoungDiagram.ofRowLensFin_rowLen μ hμ
  conv_lhs => rw [← heq]
  rw [YoungDiagram.count_transpose_rowLens_ofRowLensFin_of_lt f hf (Nat.succ_pos i) hin]
  rfl

/-- A diagram $\mu$ is $e$-restricted if and only if $e > 0$ and every positive part $k \ge 1$
appears fewer than $e$ times in the conjugate diagram $\mu^{\mathsf{t}}$. -/
theorem isERestricted_iff_count_transpose_lt {e : ℕ} {μ : YoungDiagram} :
    IsERestricted e μ ↔ 0 < e ∧ ∀ k ≥ 1, ((μ.transpose.rowLens : Multiset ℕ).count k) < e := by
  rw [isERestricted_iff]
  refine and_congr_right fun _ ↦ ⟨fun h k hk ↦ ?_, fun h i ↦ ?_⟩
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    exact count_transpose_rowLens_succ μ i ▸ h i
  · exact count_transpose_rowLens_succ μ i ▸ h (i + 1) (Nat.succ_le_succ (Nat.zero_le i))

/-- A Young diagram $\pi$ is strict if its positive row lengths are strictly decreasing:
$\pi_{i+1} < \pi_i$ for all $0 \le i < \ell(\pi)$. -/
def IsStrictDiagram (π : YoungDiagram) : Prop :=
  ∀ i < diagLength π, π.rowLen (i + 1) < π.rowLen i

/-- Definitional characterization of `IsStrictDiagram`. -/
theorem isStrictDiagram_def (π : YoungDiagram) :
    IsStrictDiagram π ↔ ∀ i < diagLength π, π.rowLen (i + 1) < π.rowLen i := by rfl

/-- Simplification equivalence for `IsStrictDiagram`. -/
@[simp, grind =]
theorem isStrictDiagram_iff {π : YoungDiagram} :
    IsStrictDiagram π ↔ ∀ i < diagLength π, π.rowLen (i + 1) < π.rowLen i := by rfl

/-- Constructive decidability of `IsStrictDiagram`. -/
instance instDecidableIsStrictDiagram (π : YoungDiagram) : Decidable (IsStrictDiagram π) :=
  decidable_of_iff (∀ i < diagLength π, π.rowLen (i + 1) < π.rowLen i) isStrictDiagram_iff.symm

/-- The empty Young diagram is strict. -/
theorem isStrictDiagram_bot : IsStrictDiagram ⊥ := by simp

/-- A Young diagram is strict if and only if its list of positive row lengths `π.rowLens` has no
duplicate entries. -/
theorem isStrictDiagram_iff_rowLens_nodup {π : YoungDiagram} :
    IsStrictDiagram π ↔ π.rowLens.Nodup := by
  rw [isStrictDiagram_iff]
  constructor
  · intro hstrict
    rw [List.nodup_iff_injective_getElem]
    rintro ⟨i, hi⟩ ⟨j, hj⟩ (hij : π.rowLens[i] = π.rowLens[j])
    rw [π.get_rowLens, π.get_rowLens] at hij
    have hlen : π.rowLens.length = diagLength π := (diagLength_eq_length_rowLens π).symm
    ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hij
        (ne_of_gt (lt_of_le_of_lt (π.rowLen_anti (i + 1) j hlt) (hstrict i (hlen ▸ hi))))
    · exact absurd hij
        (ne_of_lt (lt_of_le_of_lt (π.rowLen_anti (j + 1) i hgt) (hstrict j (hlen ▸ hj))))
  · intro hnodup i hi
    have hlen : diagLength π = π.rowLens.length := diagLength_eq_length_rowLens π
    by_cases hi1 : i + 1 < diagLength π
    · have hiL : i < π.rowLens.length := hlen ▸ hi
      have hi1L : i + 1 < π.rowLens.length := hlen ▸ hi1
      have hne : π.rowLens[i] ≠ π.rowLens[i + 1] := fun heq ↦ by
        have hinj : (⟨i, hiL⟩ : Fin π.rowLens.length) = ⟨i + 1, hi1L⟩ :=
          List.nodup_iff_injective_getElem.mp hnodup heq
        have hval : i = i + 1 := congrArg Fin.val hinj
        omega
      rw [π.get_rowLens, π.get_rowLens] at hne
      have hle : π.rowLen (i + 1) ≤ π.rowLen i := π.rowLen_anti i (i + 1) (Nat.le_succ i)
      omega
    · rw [rowLen_eq_zero_iff.mpr (Nat.not_lt.mp hi1), ← lt_diagLength_iff_rowLen_pos]
      exact hi

/-- A Young diagram $\pi$ is strict if and only if its conjugate $\pi^{\mathsf{t}}$ is
$2$-restricted. -/
theorem isStrictDiagram_iff_isERestricted_two_transpose {π : YoungDiagram} :
    IsStrictDiagram π ↔ IsERestricted 2 π.transpose := by
  rw [isStrictDiagram_iff_rowLens_nodup, ← Multiset.coe_nodup, Multiset.nodup_iff_count_le_one,
    isERestricted_iff_count_transpose_lt, π.transpose_transpose]
  refine ⟨fun h ↦ ⟨by decide, fun k _ ↦ Nat.lt_succ_of_le (h k)⟩, ?_⟩
  rintro ⟨_, h⟩ k
  rcases eq_or_ne k 0 with rfl | hk0
  · have hnotmem : (0 : ℕ) ∉ (π.rowLens : Multiset ℕ) := by
      rw [Multiset.mem_coe]
      exact fun hmem ↦ Nat.ne_of_gt (π.pos_of_mem_rowLens 0 hmem) rfl
    simp [Multiset.count_eq_zero_of_notMem hnotmem]
  · exact Nat.le_of_lt_succ (h k (Nat.one_le_iff_ne_zero.mpr hk0))

/-- A Young diagram $\mu$ is $2$-restricted if and only if its conjugate $\mu^{\mathsf{t}}$ is
strict. -/
theorem isERestricted_two_iff_isStrictDiagram_transpose {μ : YoungDiagram} :
    IsERestricted 2 μ ↔ IsStrictDiagram μ.transpose := by
  rw [isStrictDiagram_iff_isERestricted_two_transpose, μ.transpose_transpose]

/-! ### $(e, \mathbf{t})$-Restricted Multipartitions and Componentwise Conjugation -/

/-- An $m$-multipartition $\boldsymbol{\lambda}$ is $(e, \mathbf{t})$-restricted if each component
$\lambda^{(s)}$ is $e$-restricted and $\ell(\lambda^{(i)}) + t_i \le \lambda^{(i+1)}_1 + t_{i+1}$
for all $0 \le i < m - 1$. -/
def IsETRestricted {m : ℕ} (e : ℕ) (t : Fin m → ℤ) (lam : MultiPartition m) : Prop :=
  (∀ s : Fin m, IsERestricted e (lam s)) ∧
    ∀ (i : Fin m) (hi : i.1 + 1 < m),
      (diagLength (lam i) : ℤ) + t i ≤ ((lam ⟨i.1 + 1, hi⟩).rowLen 0 : ℤ) + t ⟨i.1 + 1, hi⟩

/-- Definitional characterization of `IsETRestricted`. -/
theorem isETRestricted_def {m : ℕ} (e : ℕ) (t : Fin m → ℤ) (lam : MultiPartition m) :
    IsETRestricted e t lam ↔
      (∀ s : Fin m, IsERestricted e (lam s)) ∧
        ∀ (i : Fin m) (hi : i.1 + 1 < m),
          (diagLength (lam i) : ℤ) + t i ≤
            ((lam ⟨i.1 + 1, hi⟩).rowLen 0 : ℤ) + t ⟨i.1 + 1, hi⟩ := by rfl

/-- Simplification equivalence for `IsETRestricted`. -/
@[simp, grind =]
theorem isETRestricted_iff {m : ℕ} {e : ℕ} {t : Fin m → ℤ} {lam : MultiPartition m} :
    IsETRestricted e t lam ↔
      (∀ s : Fin m, IsERestricted e (lam s)) ∧
        ∀ (i : Fin m) (hi : i.1 + 1 < m),
          (diagLength (lam i) : ℤ) + t i ≤
            ((lam ⟨i.1 + 1, hi⟩).rowLen 0 : ℤ) + t ⟨i.1 + 1, hi⟩ := by rfl

/-- Constructive decidability of `IsETRestricted`. -/
instance instDecidableIsETRestricted {m : ℕ} (e : ℕ) (t : Fin m → ℤ) (lam : MultiPartition m) :
    Decidable (IsETRestricted e t lam) := by
  have hdec : Decidable
      (∀ (i : Fin m) (hi : i.1 + 1 < m),
        (diagLength (lam i) : ℤ) + t i ≤
          ((lam ⟨i.1 + 1, hi⟩).rowLen 0 : ℤ) + t ⟨i.1 + 1, hi⟩) :=
    Fintype.decidableForallFintype
  exact decidable_of_iff _ isETRestricted_iff.symm

/-- An $m$-multipartition $\boldsymbol{\pi}$ satisfies the conjugate strict $\mathbf{t}$-restricted
condition if each component $\pi^{(s)}$ is a strict diagram and
$\pi^{(i)}_1 + t_i \le \ell(\pi^{(i+1)}) + t_{i+1}$ for all $0 \le i < m - 1$. -/
def IsStrictMultiRestricted {m : ℕ} (t : Fin m → ℤ) (pi : MultiPartition m) : Prop :=
  (∀ s : Fin m, IsStrictDiagram (pi s)) ∧
    ∀ (i : Fin m) (hi : i.1 + 1 < m),
      ((pi i).rowLen 0 : ℤ) + t i ≤ (diagLength (pi ⟨i.1 + 1, hi⟩) : ℤ) + t ⟨i.1 + 1, hi⟩

/-- Definitional characterization of `IsStrictMultiRestricted`. -/
theorem isStrictMultiRestricted_def {m : ℕ} (t : Fin m → ℤ) (pi : MultiPartition m) :
    IsStrictMultiRestricted t pi ↔
      (∀ s : Fin m, IsStrictDiagram (pi s)) ∧
        ∀ (i : Fin m) (hi : i.1 + 1 < m),
          ((pi i).rowLen 0 : ℤ) + t i ≤
            (diagLength (pi ⟨i.1 + 1, hi⟩) : ℤ) + t ⟨i.1 + 1, hi⟩ := by rfl

/-- Simplification equivalence for `IsStrictMultiRestricted`. -/
@[simp, grind =]
theorem isStrictMultiRestricted_iff {m : ℕ} {t : Fin m → ℤ} {pi : MultiPartition m} :
    IsStrictMultiRestricted t pi ↔
      (∀ s : Fin m, IsStrictDiagram (pi s)) ∧
        ∀ (i : Fin m) (hi : i.1 + 1 < m),
          ((pi i).rowLen 0 : ℤ) + t i ≤
            (diagLength (pi ⟨i.1 + 1, hi⟩) : ℤ) + t ⟨i.1 + 1, hi⟩ := by rfl

/-- Constructive decidability of `IsStrictMultiRestricted`. -/
instance instDecidableIsStrictMultiRestricted {m : ℕ} (t : Fin m → ℤ) (pi : MultiPartition m) :
    Decidable (IsStrictMultiRestricted t pi) := by
  have hdec : Decidable
      (∀ (i : Fin m) (hi : i.1 + 1 < m),
        ((pi i).rowLen 0 : ℤ) + t i ≤
          (diagLength (pi ⟨i.1 + 1, hi⟩) : ℤ) + t ⟨i.1 + 1, hi⟩) :=
    Fintype.decidableForallFintype
  exact decidable_of_iff _ isStrictMultiRestricted_iff.symm

/-- Componentwise conjugation involution $\boldsymbol{\lambda} \mapsto
((\lambda^{(1)})^{\mathsf{t}}, \dots, (\lambda^{(m)})^{\mathsf{t}})$ on $m$-multipartitions. -/
def conjMulti {m : ℕ} : MultiPartition m ≃ MultiPartition m where
  toFun lam s := (lam s).transpose
  invFun lam s := (lam s).transpose
  left_inv lam := funext fun s ↦ (lam s).transpose_transpose
  right_inv lam := funext fun s ↦ (lam s).transpose_transpose

/-- Component evaluation of `conjMulti`. -/
@[simp, grind =]
theorem conjMulti_apply {m : ℕ} (lam : MultiPartition m) (s : Fin m) :
    conjMulti lam s = (lam s).transpose := by rfl

/-- `conjMulti` is equal to its own inverse equivalence. -/
@[simp, grind =]
theorem conjMulti_symm {m : ℕ} : (conjMulti (m := m)).symm = conjMulti := by rfl

/-- Applying `conjMulti` twice returns the original multipartition. -/
@[simp, grind =]
theorem conjMulti_conjMulti {m : ℕ} (lam : MultiPartition m) : conjMulti (conjMulti lam) = lam :=
  conjMulti.left_inv lam

/-- Componentwise conjugation preserves the empty multipartition. -/
@[simp, grind =]
theorem conjMulti_empty (m : ℕ) : conjMulti (MultiPartition.empty m) = MultiPartition.empty m := by
  ext s; simp

/-- Componentwise conjugation preserves the total size $|\boldsymbol{\lambda}|$. -/
@[simp, grind =]
theorem size_conjMulti {m : ℕ} (lam : MultiPartition m) :
    MultiPartition.size (conjMulti lam) = MultiPartition.size lam := by
  simp [MultiPartition.size_def]

/-- A multipartition $\boldsymbol{\lambda}$ is $(2, \mathbf{t})$-restricted if and only if its
componentwise conjugate $\boldsymbol{\lambda}^{\mathsf{t}}$ satisfies `IsStrictMultiRestricted`. -/
theorem isETRestricted_two_iff_isStrictMultiRestricted_conjMulti {m : ℕ} (t : Fin m → ℤ)
    (lam : MultiPartition m) :
    IsETRestricted 2 t lam ↔ IsStrictMultiRestricted t (conjMulti lam) := by
  simp only [isETRestricted_iff, isStrictMultiRestricted_iff, conjMulti_apply,
    isERestricted_two_iff_isStrictDiagram_transpose, rowLen_zero_transpose, diagLength_transpose]

/-- A multipartition $\boldsymbol{\pi}$ satisfies `IsStrictMultiRestricted` if and only if its
componentwise conjugate $\boldsymbol{\pi}^{\mathsf{t}}$ is $(2, \mathbf{t})$-restricted. -/
theorem isStrictMultiRestricted_iff_isETRestricted_two_conjMulti {m : ℕ} (t : Fin m → ℤ)
    (pi : MultiPartition m) :
    IsStrictMultiRestricted t pi ↔ IsETRestricted 2 t (conjMulti pi) := by
  rw [isETRestricted_two_iff_isStrictMultiRestricted_conjMulti, conjMulti_conjMulti]

/-! ### Node $p$-Residues, Figure Benchmarks, and the $2$-Residue Statistic $\omega$ -/

/-- The mod-$p$ shifted residue $(j - i + t_s) \bmod p$ of a cell $c = (i, j)$. -/
def cellResidue (p : ℕ) (ts : ℤ) (c : ℕ × ℕ) : ℤ := (YoungDiagram.cellContent c + ts) % (p : ℤ)

/-- Definitional equality for `cellResidue`. -/
theorem cellResidue_def (p : ℕ) (ts : ℤ) (c : ℕ × ℕ) :
    cellResidue p ts c = (YoungDiagram.cellContent c + ts) % (p : ℤ) := by rfl

/-- Explicit coordinate formula for `cellResidue` on a pair $(i, j)$. -/
@[simp, grind =]
theorem cellResidue_mk (p : ℕ) (ts : ℤ) (i j : ℕ) :
    cellResidue p ts (i, j) = ((j : ℤ) - i + ts) % (p : ℤ) := by
  rw [cellResidue_def, YoungDiagram.cellContent_mk]

/-- The $p$-residue of a node $(c, s)$ in component $s$ of an $m$-multipartition with shift
sequence $\mathbf{t}$. -/
def multiNodeResidue {m : ℕ} (p : ℕ) (t : Fin m → ℤ) (s : Fin m) (c : ℕ × ℕ) : ℤ :=
  cellResidue p (t s) c

/-- Definitional equality for `multiNodeResidue`. -/
theorem multiNodeResidue_def {m : ℕ} (p : ℕ) (t : Fin m → ℤ) (s : Fin m) (c : ℕ × ℕ) :
    multiNodeResidue p t s c = cellResidue p (t s) c := by rfl

/-- Evaluation of `multiNodeResidue` reduces to `cellResidue` at shift `t s`. -/
@[simp, grind =]
theorem multiNodeResidue_apply {m : ℕ} (p : ℕ) (t : Fin m → ℤ) (s : Fin m) (c : ℕ × ℕ) :
    multiNodeResidue p t s c = cellResidue p (t s) c := by rfl

/-- Benchmark verification on the partition $\lambda = (5, 4, 4, 2)$: its conjugate diagram is
$\lambda^{\mathsf{t}} = (4, 4, 3, 3, 1)$, and its unshifted mod-$3$ cell residues match the row
lists $[0, 1, 2, 0, 1]$, $[2, 0, 1, 2]$, $[1, 2, 0, 1]$, and $[0, 1]$. -/
theorem fiveFourFourTwo_transpose_and_mod_three_residues :
    let lam := YoungDiagram.ofRowLensFin ![5, 4, 4, 2] (Fin.antitone_iff_succ_le.mpr (by decide))
    let lamT := YoungDiagram.ofRowLensFin ![4, 4, 3, 3, 1]
      (Fin.antitone_iff_succ_le.mpr (by decide))
    lam.transpose = lamT ∧
      ((List.range 5).map fun j ↦ cellResidue 3 0 (0, j)) = [0, 1, 2, 0, 1] ∧
      ((List.range 4).map fun j ↦ cellResidue 3 0 (1, j)) = [2, 0, 1, 2] ∧
      ((List.range 4).map fun j ↦ cellResidue 3 0 (2, j)) = [1, 2, 0, 1] ∧
      ((List.range 2).map fun j ↦ cellResidue 3 0 (3, j)) = [0, 1] := by
  refine ⟨?_, by simp [List.range_succ], by simp [List.range_succ],
    by simp [List.range_succ], by simp [List.range_succ]⟩
  apply YoungDiagram.rowLen_injective
  funext j
  rcases lt_or_ge j 5 with hj | hj
  · rw [YoungDiagram.transpose_rowLen_ofRowLensFin, YoungDiagram.rowLen_ofRowLensFin _ _ ⟨j, hj⟩]
    have hfin : ∀ k : Fin 5,
        (Finset.univ.filter fun i : Fin 4 ↦ k.1 < ![5, 4, 4, 2] i).card = ![4, 4, 3, 3, 1] k := by
      decide
    exact hfin ⟨j, hj⟩
  · have hcol : (YoungDiagram.ofRowLensFin ![5, 4, 4, 2]
        (Fin.antitone_iff_succ_le.mpr (by decide))).transpose.rowLen j = 0 := by
      rw [YoungDiagram.transpose_rowLen_ofRowLensFin, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro i _
      fin_cases i <;> simp at * <;> omega
    rw [hcol, YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hj]

/-- Number of cells in a single Young diagram $\mu$ having mod-$p$ residue $r$ at shift $t_s$. -/
def singleResidueCount (p : ℕ) (ts : ℤ) (r : ℤ) (μ : YoungDiagram) : ℕ :=
  (μ.cells.filter fun c ↦ cellResidue p ts c = r).card

/-- Definitional equality for `singleResidueCount`. -/
theorem singleResidueCount_def (p : ℕ) (ts : ℤ) (r : ℤ) (μ : YoungDiagram) :
    singleResidueCount p ts r μ = (μ.cells.filter fun c ↦ cellResidue p ts c = r).card := by rfl

/-- The empty Young diagram has $0$ cells of any residue. -/
@[simp, grind =]
theorem singleResidueCount_bot (p : ℕ) (ts r : ℤ) : singleResidueCount p ts r ⊥ = 0 := by
  simp [singleResidueCount_def]

/-- Total number $C_r(\boldsymbol{\lambda})$ of nodes of residue $r$ modulo $p$ across all
components of an $m$-multipartition $\boldsymbol{\lambda}$. -/
def residueCount {m : ℕ} (p : ℕ) (t : Fin m → ℤ) (r : ℤ) (lam : MultiPartition m) : ℕ :=
  ∑ s : Fin m, singleResidueCount p (t s) r (lam s)

/-- Definitional equality for `residueCount`. -/
theorem residueCount_def {m : ℕ} (p : ℕ) (t : Fin m → ℤ) (r : ℤ) (lam : MultiPartition m) :
    residueCount p t r lam = ∑ s : Fin m, singleResidueCount p (t s) r (lam s) := by rfl

/-- The empty multipartition has $0$ nodes of any residue. -/
@[simp, grind =]
theorem residueCount_empty {m : ℕ} (p : ℕ) (t : Fin m → ℤ) (r : ℤ) :
    residueCount p t r (MultiPartition.empty m) = 0 := by simp [residueCount_def]

/-- The $2$-residue difference $C_0(\mu) - C_1(\mu)$ of a single Young diagram $\mu$ at shift
$t_s$. -/
def singleTwoResidue (ts : ℤ) (μ : YoungDiagram) : ℤ :=
  (singleResidueCount 2 ts 0 μ : ℤ) - (singleResidueCount 2 ts 1 μ : ℤ)

/-- Definitional equality for `singleTwoResidue`. -/
theorem singleTwoResidue_def (ts : ℤ) (μ : YoungDiagram) :
    singleTwoResidue ts μ =
      (singleResidueCount 2 ts 0 μ : ℤ) - (singleResidueCount 2 ts 1 μ : ℤ) := by rfl

/-- The empty Young diagram has $2$-residue statistic $0$. -/
@[simp, grind =]
theorem singleTwoResidue_bot (ts : ℤ) : singleTwoResidue ts ⊥ = 0 := by simp [singleTwoResidue_def]

/-- The $2$-residue statistic $\omega(\boldsymbol{\lambda}) = C_0(\boldsymbol{\lambda}) -
C_1(\boldsymbol{\lambda})$ of an $m$-multipartition $\boldsymbol{\lambda}$. -/
def twoResidue {m : ℕ} (t : Fin m → ℤ) (lam : MultiPartition m) : ℤ :=
  (residueCount 2 t 0 lam : ℤ) - (residueCount 2 t 1 lam : ℤ)

/-- Definitional equality for `twoResidue`. -/
theorem twoResidue_def {m : ℕ} (t : Fin m → ℤ) (lam : MultiPartition m) :
    twoResidue t lam = (residueCount 2 t 0 lam : ℤ) - (residueCount 2 t 1 lam : ℤ) := by rfl

/-- The empty multipartition has $2$-residue statistic $0$. -/
@[simp, grind =]
theorem twoResidue_empty {m : ℕ} (t : Fin m → ℤ) : twoResidue t (MultiPartition.empty m) = 0 := by
  simp [twoResidue_def]

/-- The $2$-residue statistic $\omega(\boldsymbol{\lambda})$ decomposes as the sum of component
$2$-residues $\sum_{s=1}^m \omega_{t_s}(\lambda^{(s)})$. -/
theorem twoResidue_eq_sum_singleTwoResidue {m : ℕ} (t : Fin m → ℤ) (lam : MultiPartition m) :
    twoResidue t lam = ∑ s : Fin m, singleTwoResidue (t s) (lam s) := by
  simp [twoResidue_def, residueCount_def, singleTwoResidue_def, Finset.sum_sub_distrib]

/-- Every cell of $\mu$ has mod-$2$ residue either $0$ or $1$, so the mod-$2$ residue counts sum
to $|\mu|$. -/
theorem singleResidueCount_zero_add_one (ts : ℤ) (μ : YoungDiagram) :
    singleResidueCount 2 ts 0 μ + singleResidueCount 2 ts 1 μ = μ.card := by
  rw [singleResidueCount_def, singleResidueCount_def]
  have hfilter : (μ.cells.filter fun c ↦ cellResidue 2 ts c = 1) =
      (μ.cells.filter fun c ↦ ¬ cellResidue 2 ts c = 0) := by
    refine Finset.filter_congr fun c _ ↦ ?_
    rw [cellResidue_def]; omega
  rw [hfilter]
  exact Finset.card_filter_add_card_filter_not _

/-- Across an $m$-multipartition $\boldsymbol{\lambda}$, the mod-$2$ residue counts $C_0 + C_1$
sum to $|\boldsymbol{\lambda}|$. -/
theorem residueCount_zero_add_one {m : ℕ} (t : Fin m → ℤ) (lam : MultiPartition m) :
    residueCount 2 t 0 lam + residueCount 2 t 1 lam = MultiPartition.size lam := by
  rw [residueCount_def, residueCount_def, ← Finset.sum_add_distrib, MultiPartition.size_def]
  exact Finset.sum_congr rfl fun s _ ↦ singleResidueCount_zero_add_one (t s) (lam s)

/-- Cell-by-cell $\pm 1$ sum representation of `singleTwoResidue`. -/
theorem singleTwoResidue_eq_sum_cells (ts : ℤ) (μ : YoungDiagram) :
    singleTwoResidue ts μ =
      ∑ c ∈ μ.cells, if (YoungDiagram.cellContent c + ts) % 2 = 0 then (1 : ℤ) else -1 := by
  rw [singleTwoResidue_def, singleResidueCount_def, singleResidueCount_def]
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [cellResidue_def]
  rcases Int.emod_two_eq_zero_or_one (YoungDiagram.cellContent c + ts) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Row-by-row $\pm 1$ sum representation of `singleTwoResidue`. -/
theorem singleTwoResidue_eq_sum_rows (ts : ℤ) (μ : YoungDiagram) :
    singleTwoResidue ts μ =
      ∑ i ∈ Finset.range (diagLength μ), ∑ j ∈ Finset.range (μ.rowLen i),
        if ((j : ℤ) - i + ts) % 2 = 0 then (1 : ℤ) else -1 := by
  rw [singleTwoResidue_eq_sum_cells, sum_cells_eq_sum_diagLength]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [YoungDiagram.cellContent_mk]

/-- Shifting $t_s$ by $+1$ negates `singleTwoResidue`. -/
@[simp, grind =]
theorem singleTwoResidue_add_one (ts : ℤ) (μ : YoungDiagram) :
    singleTwoResidue (ts + 1) μ = -singleTwoResidue ts μ := by
  rw [singleTwoResidue_eq_sum_cells, singleTwoResidue_eq_sum_cells, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hmod : (YoungDiagram.cellContent c + (ts + 1)) % 2 = 0 ↔
      ¬ (YoungDiagram.cellContent c + ts) % 2 = 0 := by omega
  by_cases h : (YoungDiagram.cellContent c + ts) % 2 = 0
  · simp [h, hmod.not.mpr (not_not.mpr h)]
  · simp [h, hmod.mpr h]

/-- Special case $t_s = 1$: `singleTwoResidue 1 μ = -singleTwoResidue 0 μ`. -/
@[simp, grind =]
theorem singleTwoResidue_one (μ : YoungDiagram) : singleTwoResidue 1 μ = -singleTwoResidue 0 μ := by
  simpa using singleTwoResidue_add_one 0 μ

/-- `singleTwoResidue` depends on the shift $t_s$ only modulo $2$. -/
theorem singleTwoResidue_congr_emod_two {ts₁ ts₂ : ℤ} (h : ts₁ % 2 = ts₂ % 2)
    (μ : YoungDiagram) : singleTwoResidue ts₁ μ = singleTwoResidue ts₂ μ := by
  rw [singleTwoResidue_eq_sum_cells, singleTwoResidue_eq_sum_cells]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hc : (YoungDiagram.cellContent c + ts₁) % 2 = (YoungDiagram.cellContent c + ts₂) % 2 := by
    omega
  rw [hc]

/-- Mod-$2$ cell residue is invariant under coordinate swap $(i, j) \mapsto (j, i)$ for any shift
$t_s \in \mathbb{Z}$. -/
theorem cellResidue_two_swap (ts : ℤ) (c : ℕ × ℕ) :
    cellResidue 2 ts c.swap = cellResidue 2 ts c := by
  rw [cellResidue_def, cellResidue_def, YoungDiagram.cellContent_swap]; omega

/-- Mod-$2$ residue counts are invariant under diagram conjugation $\mu \mapsto
\mu^{\mathsf{t}}$. -/
@[simp, grind =]
theorem singleResidueCount_two_transpose (ts r : ℤ) (μ : YoungDiagram) :
    singleResidueCount 2 ts r μ.transpose = singleResidueCount 2 ts r μ := by
  rw [singleResidueCount_def, singleResidueCount_def]
  refine Finset.card_bij (fun c _ ↦ c.swap) ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_filter, YoungDiagram.mem_cells] at hc ⊢
    exact ⟨μ.mem_transpose.mp hc.1, by rw [cellResidue_two_swap, hc.2]⟩
  · intro c₁ _ c₂ _ h
    exact (Equiv.prodComm ℕ ℕ).injective h
  · intro c hc
    rw [Finset.mem_filter, YoungDiagram.mem_cells] at hc
    refine ⟨c.swap, ?_, c.swap_swap⟩
    rw [Finset.mem_filter, YoungDiagram.mem_cells]
    exact ⟨μ.mem_transpose.mpr (by simpa using hc.1), by rw [cellResidue_two_swap, hc.2]⟩

/-- `singleTwoResidue` is invariant under diagram conjugation $\mu \mapsto \mu^{\mathsf{t}}$. -/
@[simp, grind =]
theorem singleTwoResidue_transpose (ts : ℤ) (μ : YoungDiagram) :
    singleTwoResidue ts μ.transpose = singleTwoResidue ts μ := by simp [singleTwoResidue_def]

/-- Multipartition mod-$2$ residue counts are invariant under `conjMulti`. -/
@[simp, grind =]
theorem residueCount_two_conjMulti {m : ℕ} (t : Fin m → ℤ) (r : ℤ) (lam : MultiPartition m) :
    residueCount 2 t r (conjMulti lam) = residueCount 2 t r lam := by simp [residueCount_def]

/-- The $2$-residue statistic $\omega$ is invariant under componentwise conjugation `conjMulti`. -/
@[simp, grind =]
theorem twoResidue_conjMulti {m : ℕ} (t : Fin m → ℤ) (lam : MultiPartition m) :
    twoResidue t (conjMulti lam) = twoResidue t lam := by simp [twoResidue_def]

/-- For any diagram $\mu$ and shift $t_s$, the $2$-residue statistic has the same mod-$2$ parity
as $|\mu|$. -/
theorem singleTwoResidue_emod_two (ts : ℤ) (μ : YoungDiagram) :
    singleTwoResidue ts μ % 2 = (μ.card : ℤ) % 2 := by
  have hsum := singleResidueCount_zero_add_one ts μ
  rw [singleTwoResidue_def]; omega

/-- For any $m$-multipartition $\boldsymbol{\lambda}$ and shift $\mathbf{t}$,
$\omega(\boldsymbol{\lambda}) \equiv |\boldsymbol{\lambda}| \pmod{2}$. -/
theorem twoResidue_emod_two {m : ℕ} (t : Fin m → ℤ) (lam : MultiPartition m) :
    twoResidue t lam % 2 = (MultiPartition.size lam : ℤ) % 2 := by
  have hsum := residueCount_zero_add_one t lam
  rw [twoResidue_def]; omega

/-- The $2$-residue statistic $\omega(\boldsymbol{\lambda})$ lies in the closed interval
$[ -|\boldsymbol{\lambda}|, |\boldsymbol{\lambda}| ]$. -/
theorem twoResidue_mem_Icc {m : ℕ} (t : Fin m → ℤ) (lam : MultiPartition m) :
    twoResidue t lam ∈ Finset.Icc (-(MultiPartition.size lam : ℤ)) (MultiPartition.size lam) := by
  have hsum := residueCount_zero_add_one t lam
  rw [Finset.mem_Icc, twoResidue_def]; omega

/-! ### Ariki--Mathas Shifts and Finite Sets $\Lambda^{a,m}(n)$, $\Lambda_\omega^{a,m}(n)$ -/

/-- The Ariki--Mathas shift sequence $\mathbf{t} = (t_1, \dots, t_m)$ given in $0$-based indexing
by $t_s = 0$ for $s < a$ and $t_s = 1$ for $s \ge a$. -/
def arikiShift (a m : ℕ) : Fin m → ℤ := fun s ↦ if s.1 < a then 0 else 1

/-- Unapplied definitional equality for `arikiShift`. -/
theorem arikiShift_def (a m : ℕ) : arikiShift a m = fun s ↦ if s.1 < a then 0 else 1 := by rfl

/-- Component evaluation of `arikiShift`. -/
@[simp, grind =]
theorem arikiShift_apply (a m : ℕ) (s : Fin m) :
    arikiShift a m s = if s.1 < a then 0 else 1 := by rfl

/-- Consecutive differences of `arikiShift` equal the Kronecker step $\delta_{i+1, a}$. -/
theorem arikiShift_succ_sub (a m : ℕ) (i : Fin m) (hi : i.1 + 1 < m) :
    arikiShift a m ⟨i.1 + 1, hi⟩ - arikiShift a m i = if i.1 + 1 = a then 1 else 0 := by
  simp only [arikiShift_apply]; split_ifs <;> omega

/-- Explicit $\mathbb{N}$-valued characterization of `IsStrictMultiRestricted (arikiShift a m)`:
each $\pi^{(s)}$ is strict, $\pi^{(i)}_1 \le \ell(\pi^{(i+1)})$ for $i + 1 \ne a$, and
$\pi^{(a-1)}_1 \le \ell(\pi^{(a)}) + 1$ when $1 \le a < m$. -/
theorem isStrictMultiRestricted_arikiShift_iff {a m : ℕ} {pi : MultiPartition m} :
    IsStrictMultiRestricted (arikiShift a m) pi ↔
      (∀ s : Fin m, IsStrictDiagram (pi s)) ∧
        ∀ (i : Fin m) (hi : i.1 + 1 < m),
          (pi i).rowLen 0 ≤ diagLength (pi ⟨i.1 + 1, hi⟩) + if i.1 + 1 = a then 1 else 0 := by
  rw [isStrictMultiRestricted_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
  have hdiff := arikiShift_succ_sub a m i hi
  split_ifs at hdiff ⊢ <;> omega

/-- Finite set of all Young diagrams of cardinality $n$, constructed from `Nat.Partition n`. -/
def youngDiagramsOfCard (n : ℕ) : Finset YoungDiagram :=
  (Finset.univ : Finset (Nat.Partition n)).map
    ⟨YoungDiagram.ofPartition, fun _ _ h ↦
      (YoungDiagram.equivPartition (n := n)).symm.injective (Subtype.ext h)⟩

/-- Definitional equality for `youngDiagramsOfCard`. -/
theorem youngDiagramsOfCard_def (n : ℕ) :
    youngDiagramsOfCard n =
      (Finset.univ : Finset (Nat.Partition n)).map
        ⟨YoungDiagram.ofPartition, fun _ _ h ↦
          (YoungDiagram.equivPartition (n := n)).symm.injective (Subtype.ext h)⟩ := by rfl

/-- A Young diagram belongs to `youngDiagramsOfCard n` if and only if its size is $n$. -/
@[simp, grind =]
theorem mem_youngDiagramsOfCard {n : ℕ} {μ : YoungDiagram} :
    μ ∈ youngDiagramsOfCard n ↔ μ.card = n := by
  rw [youngDiagramsOfCard_def, Finset.mem_map]
  exact ⟨fun ⟨p, _, hp⟩ ↦ hp ▸ YoungDiagram.card_ofPartition p, fun h ↦
    ⟨μ.toPartition h, Finset.mem_univ _, YoungDiagram.ofPartition_toPartition h⟩⟩

/-- Finite set of all $m$-multipartitions of total size $n$. -/
def multiPartitionsOfSize (m n : ℕ) : Finset (MultiPartition m) :=
  (Fintype.piFinset fun _ : Fin m ↦ (Finset.range (n + 1)).biUnion youngDiagramsOfCard).filter
    fun pi ↦ MultiPartition.size pi = n

/-- Definitional equality for `multiPartitionsOfSize`. -/
theorem multiPartitionsOfSize_def (m n : ℕ) :
    multiPartitionsOfSize m n =
      (Fintype.piFinset fun _ : Fin m ↦ (Finset.range (n + 1)).biUnion youngDiagramsOfCard).filter
        fun pi ↦ MultiPartition.size pi = n := by rfl

/-- An $m$-multipartition belongs to `multiPartitionsOfSize m n` if and only if its total size is
$n$. -/
@[simp, grind =]
theorem mem_multiPartitionsOfSize {m n : ℕ} {pi : MultiPartition m} :
    pi ∈ multiPartitionsOfSize m n ↔ MultiPartition.size pi = n := by
  rw [multiPartitionsOfSize_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨And.right, fun hsize ↦ ⟨fun i ↦ ?_, hsize⟩⟩
  rw [Finset.mem_biUnion]
  refine ⟨(pi i).card, Finset.mem_range.mpr ?_, mem_youngDiagramsOfCard.mpr rfl⟩
  have hle : (pi i).card ≤ MultiPartition.size pi := by
    rw [MultiPartition.size_def]
    exact Finset.single_le_sum (f := fun j : Fin m ↦ (pi j).card)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Finite set $\Lambda^{a,m}(n)$ of $m$-multipartitions of $n$ in the paper's working conjugate
strict realization (`IsStrictMultiRestricted (arikiShift a m)`). -/
def lambdaSet (a m n : ℕ) : Finset (MultiPartition m) :=
  (multiPartitionsOfSize m n).filter (IsStrictMultiRestricted (arikiShift a m))

/-- Definitional equality for `lambdaSet`. -/
theorem lambdaSet_def (a m n : ℕ) :
    lambdaSet a m n =
      (multiPartitionsOfSize m n).filter (IsStrictMultiRestricted (arikiShift a m)) := by rfl

/-- Membership characterization for `lambdaSet a m n`. -/
@[simp, grind =]
theorem mem_lambdaSet {a m n : ℕ} {pi : MultiPartition m} :
    pi ∈ lambdaSet a m n ↔
      MultiPartition.size pi = n ∧ IsStrictMultiRestricted (arikiShift a m) pi := by
  rw [lambdaSet_def, Finset.mem_filter, mem_multiPartitionsOfSize]

/-- Finite set $\Lambda_\omega^{a,m}(n)$ of multipartitions $\boldsymbol{\pi} \in \Lambda^{a,m}(n)$
having $2$-residue statistic $\omega(\boldsymbol{\pi}) = \omega$. -/
def lambdaResidueSet (a m : ℕ) (ω : ℤ) (n : ℕ) : Finset (MultiPartition m) :=
  (lambdaSet a m n).filter fun pi ↦ twoResidue (arikiShift a m) pi = ω

/-- Definitional equality for `lambdaResidueSet`. -/
theorem lambdaResidueSet_def (a m : ℕ) (ω : ℤ) (n : ℕ) :
    lambdaResidueSet a m ω n =
      (lambdaSet a m n).filter fun pi ↦ twoResidue (arikiShift a m) pi = ω := by rfl

/-- Membership characterization for `lambdaResidueSet a m ω n`. -/
@[simp, grind =]
theorem mem_lambdaResidueSet {a m : ℕ} {ω : ℤ} {n : ℕ} {pi : MultiPartition m} :
    pi ∈ lambdaResidueSet a m ω n ↔
      pi ∈ lambdaSet a m n ∧ twoResidue (arikiShift a m) pi = ω := by
  rw [lambdaResidueSet_def, Finset.mem_filter]

/-- Direct $(2, \mathbf{t})$-restricted counterpart of $\Lambda^{a,m}(n)$ prior to componentwise
conjugation. -/
def etLambdaSet (a m n : ℕ) : Finset (MultiPartition m) :=
  (multiPartitionsOfSize m n).filter (IsETRestricted 2 (arikiShift a m))

/-- Definitional equality for `etLambdaSet`. -/
theorem etLambdaSet_def (a m n : ℕ) :
    etLambdaSet a m n =
      (multiPartitionsOfSize m n).filter (IsETRestricted 2 (arikiShift a m)) := by rfl

/-- Membership characterization for `etLambdaSet a m n`. -/
@[simp, grind =]
theorem mem_etLambdaSet {a m n : ℕ} {lam : MultiPartition m} :
    lam ∈ etLambdaSet a m n ↔
      MultiPartition.size lam = n ∧ IsETRestricted 2 (arikiShift a m) lam := by
  rw [etLambdaSet_def, Finset.mem_filter, mem_multiPartitionsOfSize]

/-- Direct $(2, \mathbf{t})$-restricted counterpart of $\Lambda_\omega^{a,m}(n)$ prior to
componentwise conjugation. -/
def etLambdaResidueSet (a m : ℕ) (ω : ℤ) (n : ℕ) : Finset (MultiPartition m) :=
  (etLambdaSet a m n).filter fun lam ↦ twoResidue (arikiShift a m) lam = ω

/-- Definitional equality for `etLambdaResidueSet`. -/
theorem etLambdaResidueSet_def (a m : ℕ) (ω : ℤ) (n : ℕ) :
    etLambdaResidueSet a m ω n =
      (etLambdaSet a m n).filter fun lam ↦ twoResidue (arikiShift a m) lam = ω := by rfl

/-- Membership characterization for `etLambdaResidueSet a m ω n`. -/
@[simp, grind =]
theorem mem_etLambdaResidueSet {a m : ℕ} {ω : ℤ} {n : ℕ} {lam : MultiPartition m} :
    lam ∈ etLambdaResidueSet a m ω n ↔
      lam ∈ etLambdaSet a m n ∧ twoResidue (arikiShift a m) lam = ω := by
  rw [etLambdaResidueSet_def, Finset.mem_filter]

/-- Componentwise conjugation `conjMulti` maps `etLambdaSet a m n` bijectively onto
`lambdaSet a m n`. -/
theorem map_conjMulti_etLambdaSet (a m n : ℕ) :
    (etLambdaSet a m n).map conjMulti.toEmbedding = lambdaSet a m n := by
  ext pi
  rw [Finset.mem_map_equiv, conjMulti_symm, mem_etLambdaSet, mem_lambdaSet, size_conjMulti,
    ← isStrictMultiRestricted_iff_isETRestricted_two_conjMulti]

/-- Explicit equivalence between the $(2, \mathbf{t})$-restricted set `etLambdaSet a m n` and the
conjugate strict set `lambdaSet a m n`. -/
def etLambdaSetEquiv (a m n : ℕ) : etLambdaSet a m n ≃ lambdaSet a m n where
  toFun x := ⟨conjMulti x.1, map_conjMulti_etLambdaSet a m n ▸
    Finset.mem_map_of_mem conjMulti.toEmbedding x.2⟩
  invFun y := ⟨conjMulti y.1, by
    have hy : y.1 ∈ (etLambdaSet a m n).map conjMulti.toEmbedding := by
      rw [map_conjMulti_etLambdaSet]; exact y.2
    rwa [Finset.mem_map_equiv, conjMulti_symm] at hy⟩
  left_inv x := Subtype.ext (conjMulti_conjMulti x.1)
  right_inv y := Subtype.ext (conjMulti_conjMulti y.1)

/-- `etLambdaSet a m n` and `lambdaSet a m n` have the exact same cardinality. -/
theorem card_etLambdaSet_eq (a m n : ℕ) : (etLambdaSet a m n).card = (lambdaSet a m n).card := by
  rw [← map_conjMulti_etLambdaSet, Finset.card_map]

/-- Componentwise conjugation `conjMulti` maps `etLambdaResidueSet a m ω n` bijectively onto
`lambdaResidueSet a m ω n`. -/
theorem map_conjMulti_etLambdaResidueSet (a m : ℕ) (ω : ℤ) (n : ℕ) :
    (etLambdaResidueSet a m ω n).map conjMulti.toEmbedding = lambdaResidueSet a m ω n := by
  ext pi
  rw [Finset.mem_map_equiv, conjMulti_symm, mem_etLambdaResidueSet, mem_lambdaResidueSet,
    mem_etLambdaSet, mem_lambdaSet, size_conjMulti, twoResidue_conjMulti,
    ← isStrictMultiRestricted_iff_isETRestricted_two_conjMulti]

/-- Explicit equivalence between `etLambdaResidueSet a m ω n` and `lambdaResidueSet a m ω n`. -/
def etLambdaResidueSetEquiv (a m : ℕ) (ω : ℤ) (n : ℕ) :
    etLambdaResidueSet a m ω n ≃ lambdaResidueSet a m ω n where
  toFun x := ⟨conjMulti x.1, map_conjMulti_etLambdaResidueSet a m ω n ▸
    Finset.mem_map_of_mem conjMulti.toEmbedding x.2⟩
  invFun y := ⟨conjMulti y.1, by
    have hy : y.1 ∈ (etLambdaResidueSet a m ω n).map conjMulti.toEmbedding := by
      rw [map_conjMulti_etLambdaResidueSet]; exact y.2
    rwa [Finset.mem_map_equiv, conjMulti_symm] at hy⟩
  left_inv x := Subtype.ext (conjMulti_conjMulti x.1)
  right_inv y := Subtype.ext (conjMulti_conjMulti y.1)

/-- `etLambdaResidueSet a m ω n` and `lambdaResidueSet a m ω n` have the exact same cardinality. -/
theorem card_etLambdaResidueSet_eq (a m : ℕ) (ω : ℤ) (n : ℕ) :
    (etLambdaResidueSet a m ω n).card = (lambdaResidueSet a m ω n).card := by
  rw [← map_conjMulti_etLambdaResidueSet, Finset.card_map]

/-- Parity vanishing: if $\omega \not\equiv n \pmod{2}$, then $\Lambda_\omega^{a,m}(n)$ is empty. -/
theorem lambdaResidueSet_eq_empty_of_emod_ne {a m : ℕ} {ω : ℤ} {n : ℕ}
    (h : ω % 2 ≠ (n : ℤ) % 2) : lambdaResidueSet a m ω n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro pi hpi
  rw [mem_lambdaResidueSet, mem_lambdaSet] at hpi
  have hmod := twoResidue_emod_two (arikiShift a m) pi
  rw [hpi.2, hpi.1.1] at hmod
  exact h hmod

/-- Support bound: if $\omega \notin [-n, n]$, then $\Lambda_\omega^{a,m}(n)$ is empty. -/
theorem lambdaResidueSet_eq_empty_of_notMem_Icc {a m : ℕ} {ω : ℤ} {n : ℕ}
    (h : ω ∉ Finset.Icc (-(n : ℤ)) n) : lambdaResidueSet a m ω n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro pi hpi
  rw [mem_lambdaResidueSet, mem_lambdaSet] at hpi
  have hmem := twoResidue_mem_Icc (arikiShift a m) pi
  rw [hpi.2, hpi.1.1] at hmem
  exact h hmem

/-- Fiberwise decomposition of $|\Lambda^{a,m}(n)|$ across $\omega \in [-n, n]$. -/
theorem card_lambdaSet_eq_sum_Icc (a m n : ℕ) :
    (lambdaSet a m n).card = ∑ ω ∈ Finset.Icc (-(n : ℤ)) n, (lambdaResidueSet a m ω n).card := by
  have hmaps : ∀ pi ∈ lambdaSet a m n,
      twoResidue (arikiShift a m) pi ∈ Finset.Icc (-(n : ℤ)) n := fun pi hpi ↦ by
    rw [mem_lambdaSet] at hpi
    simpa [hpi.1] using twoResidue_mem_Icc (arikiShift a m) pi
  exact Finset.card_eq_sum_card_fiberwise hmaps

/-- Infinite-sum decomposition $\sum_{\omega \in \mathbb{Z}} |\Lambda_\omega^{a,m}(n)| =
|\Lambda^{a,m}(n)|$ in any topological additive monoid with $1$. -/
theorem hasSum_card_lambdaResidueSet {R : Type*} [AddCommMonoidWithOne R] [TopologicalSpace R]
    (a m n : ℕ) :
    HasSum (fun ω : ℤ ↦ ((lambdaResidueSet a m ω n).card : R)) ((lambdaSet a m n).card : R) := by
  rw [card_lambdaSet_eq_sum_Icc a m n, Nat.cast_sum]
  refine hasSum_sum_of_ne_finset_zero fun ω hω ↦ ?_
  rw [lambdaResidueSet_eq_empty_of_notMem_Icc hω]; simp

/-- Natural-number `HasSum` specialization $\sum_{\omega \in \mathbb{Z}} |\Lambda_\omega^{a,m}(n)|
= |\Lambda^{a,m}(n)|$. -/
theorem hasSum_card_lambdaResidueSet_nat (a m n : ℕ) :
    HasSum (fun ω : ℤ ↦ (lambdaResidueSet a m ω n).card) (lambdaSet a m n).card := by
  simpa using hasSum_card_lambdaResidueSet (R := ℕ) a m n

/-- Boundary shift equality $\Lambda^{0,m}(n) = \Lambda^{m,m}(n)$, since all consecutive shift
differences vanish in both $t = (1, \dots, 1)$ and $t = (0, \dots, 0)$. -/
theorem lambdaSet_zero_eq_self (m n : ℕ) : lambdaSet 0 m n = lambdaSet m m n := by
  ext pi
  simp only [mem_lambdaSet, isStrictMultiRestricted_arikiShift_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
  simp [Nat.ne_of_lt hi]

/-- At $(a, m) = (1, 1)$, $\Lambda^{1,1}(n)$ is in bijection with partitions of $n$ into distinct
parts (`Nat.Partition.distincts n`). -/
theorem card_lambdaSet_one_one (n : ℕ) :
    (lambdaSet 1 1 n).card = (Nat.Partition.distincts n).card := by
  symm
  refine Finset.card_bij (fun p _ ↦ fun _ : Fin 1 ↦ YoungDiagram.ofPartition p) ?_ ?_ ?_
  · intro p hp
    rw [Nat.Partition.distincts, Finset.mem_filter] at hp
    rw [mem_lambdaSet]
    refine ⟨by simp [MultiPartition.size_def], fun _ ↦ ?_, fun _ hi ↦ by omega⟩
    rw [isStrictDiagram_iff_rowLens_nodup, YoungDiagram.rowLens_ofPartition_eq_sort_parts,
      ← Multiset.coe_nodup, Multiset.sort_eq]
    exact hp.2
  · intro p₁ _ p₂ _ h
    exact (YoungDiagram.equivPartition (n := n)).symm.injective (Subtype.ext (congrFun h 0))
  · intro pi hpi
    rw [mem_lambdaSet] at hpi
    have hcard : (pi 0).card = n := by simpa [MultiPartition.size_def] using hpi.1
    refine ⟨(pi 0).toPartition hcard, ?_, ?_⟩
    · rw [Nat.Partition.distincts, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change ((pi 0).rowLens : Multiset ℕ).Nodup
      exact Multiset.coe_nodup.mpr (isStrictDiagram_iff_rowLens_nodup.mp (hpi.2.1 0))
    · funext s
      rw [Fin.eq_zero s]
      exact YoungDiagram.ofPartition_toPartition hcard

end Papers.arxiv_2209_07713
