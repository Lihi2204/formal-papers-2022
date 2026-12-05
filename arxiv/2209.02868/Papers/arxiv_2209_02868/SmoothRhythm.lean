module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fumio Hazama, "Construction of smooth rhythms
through a monotone invariant measure", arXiv:2209.02868 (v1), https://arxiv.org/abs/2209.02868v1.
Original paper copyright (c) 2022 Fumio Hazama, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md.
-/

public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Papers.arxiv_2209_02868.Defs
public import Papers.arxiv_2209_02868.RhythmQuotient

/-!
# Difference-Space Observables

This module formalizes the Section 4 difference-space observables of Fumio Hazama,
*Construction of smooth rhythms through a monotone invariant measure* (`arXiv:2209.02868v1`):

1. **Adjacent coordinate transposition** (`Papers.arxiv_2209_02868.adjacentSwap`): exchanges
   coordinates $k$ and $k +_n 1$ of a difference vector $\boldsymbol{d} \in \mathbf{D}_N^n$.
2. **Content** (`Papers.arxiv_2209_02868.diffContent`,
   `Papers.arxiv_2209_02868.markedDiffContent`): the multiset of entries of a difference vector
   or marked difference, invariant under adjacent transpositions.
3. **Maximum, minimum, width, and max-marked predicate** (`Papers.arxiv_2209_02868.diffMax`,
   `Papers.arxiv_2209_02868.diffMin`, `Papers.arxiv_2209_02868.diffWidth`,
   `Papers.arxiv_2209_02868.markedDiffWidth`, `Papers.arxiv_2209_02868.markedDiffMax`,
   `Papers.arxiv_2209_02868.IsMaxMarked`): extrema and spread of difference entries, invariance
   under equal content and adjacent transpositions, and width-one characterizations.

The rhythm averaging self-map $Rav$, its difference descent, the periodicity definition of
smoothness `IsSmooth`, and the smoothness criterion live in
`Papers.arxiv_2209_02868.RhythmAveraging`.

## Main declarations

- `Papers.arxiv_2209_02868.adjacentSwap`: adjacent coordinate transposition $ad_k$ on
  `Papers.arxiv_2209_02868.RhythmDiff`.
- `Papers.arxiv_2209_02868.diffContent`, `Papers.arxiv_2209_02868.markedDiffContent`:
  multiset content $Cont$.
- `Papers.arxiv_2209_02868.diffMax`, `Papers.arxiv_2209_02868.diffMin`,
  `Papers.arxiv_2209_02868.diffWidth`, `Papers.arxiv_2209_02868.markedDiffWidth`,
  `Papers.arxiv_2209_02868.markedDiffMax`, `Papers.arxiv_2209_02868.IsMaxMarked`: maximum,
  minimum, width $w$, and max-marked predicate.

## Source correspondence

Formalization of Section 4 observables (lines 618–668) of
`rhythm_paper_another_smooth_ver2.tex` (`arXiv:2209.02868v1`):

- Adjacent transposition $ad_k$ (`line 618`): `Papers.arxiv_2209_02868.adjacentSwap`,
  `Papers.arxiv_2209_02868.adjacentSwap_def`,
  `Papers.arxiv_2209_02868.adjacentSwap_entry_apply`,
  `Papers.arxiv_2209_02868.adjacentSwap_entry_self`,
  `Papers.arxiv_2209_02868.adjacentSwap_entry_succ`,
  `Papers.arxiv_2209_02868.adjacentSwap_entry_of_ne`.
- Definition 4.1 (2) (`line 635`): `Papers.arxiv_2209_02868.diffContent`,
  `Papers.arxiv_2209_02868.diffContent_def`, `Papers.arxiv_2209_02868.mem_diffContent_iff`,
  `Papers.arxiv_2209_02868.diffContent_adjacentSwap`,
  `Papers.arxiv_2209_02868.markedDiffContent`,
  `Papers.arxiv_2209_02868.markedDiffContent_def`,
  `Papers.arxiv_2209_02868.markedDiffContent_mk`.
- Width and Definition 4.2 (`lines 648, 666–668`): `Papers.arxiv_2209_02868.diffMax`,
  `Papers.arxiv_2209_02868.diffMin`, `Papers.arxiv_2209_02868.diffWidth`,
  `Papers.arxiv_2209_02868.markedDiffWidth`, `Papers.arxiv_2209_02868.markedDiffMax`,
  `Papers.arxiv_2209_02868.IsMaxMarked`, and their API lemmas.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_02868

/-! ### Adjacent coordinate transposition -/

section AdjacentSwap

/-- Adjacent coordinate transposition $ad_k : \mathbf{D}_N^n \to \mathbf{D}_N^n$ exchanging
coordinates $k$ and $k +_n 1$ of a difference vector. -/
def adjacentSwap {N n : ℕ} (k : Fin n) (d : RhythmDiff N n) : RhythmDiff N n where
  entry := d.entry ∘ Equiv.swap k (addInt k 1)
  entry_pos i := d.entry_pos (Equiv.swap k (addInt k 1) i)
  sum_entry_eq :=
    (Equiv.sum_comp (Equiv.swap k (addInt k 1))
      (fun i ↦ ((d.entry i).val : ℤ))).trans d.sum_entry_eq

/-- Definitional unfolding of the entry tuple of `Papers.arxiv_2209_02868.adjacentSwap`. -/
lemma adjacentSwap_def {N n : ℕ} (k : Fin n) (d : RhythmDiff N n) :
    (adjacentSwap k d).entry = d.entry ∘ Equiv.swap k (addInt k 1) :=
  rfl

@[simp]
lemma adjacentSwap_entry_apply {N n : ℕ} (k : Fin n) (d : RhythmDiff N n) (i : Fin n) :
    (adjacentSwap k d).entry i = d.entry (Equiv.swap k (addInt k 1) i) :=
  rfl

/-- Value of `adjacentSwap k d` at the marked coordinate $k$. -/
lemma adjacentSwap_entry_self {N n : ℕ} (k : Fin n) (d : RhythmDiff N n) :
    (adjacentSwap k d).entry k = d.entry (addInt k 1) := by
  simp

/-- Value of `adjacentSwap k d` at the successor coordinate $k +_n 1$. -/
lemma adjacentSwap_entry_succ {N n : ℕ} (k : Fin n) (d : RhythmDiff N n) :
    (adjacentSwap k d).entry (addInt k 1) = d.entry k := by
  simp

/-- Coordinates outside $\{k, k +_n 1\}$ are fixed by `Papers.arxiv_2209_02868.adjacentSwap`. -/
lemma adjacentSwap_entry_of_ne {N n : ℕ} (k : Fin n) (d : RhythmDiff N n) {i : Fin n}
    (hi1 : i ≠ k) (hi2 : i ≠ addInt k 1) :
    (adjacentSwap k d).entry i = d.entry i := by
  simp [Equiv.swap_apply_of_ne_of_ne hi1 hi2]

end AdjacentSwap

/-! ### Difference content -/

section Content

/-- The multiset content $Cont(\boldsymbol{d})$ of all entries of a difference vector
$\boldsymbol{d} \in \mathbf{D}_N^n$. -/
def diffContent {N n : ℕ} (d : RhythmDiff N n) : Multiset (Fin N) :=
  Finset.univ.val.map d.entry

/-- Definitional unfolding of `Papers.arxiv_2209_02868.diffContent`. -/
lemma diffContent_def {N n : ℕ} (d : RhythmDiff N n) :
    diffContent d = Finset.univ.val.map d.entry :=
  rfl

@[simp]
lemma mem_diffContent_iff {N n : ℕ} (d : RhythmDiff N n) (x : Fin N) :
    x ∈ diffContent d ↔ ∃ i : Fin n, d.entry i = x := by
  simp [diffContent_def]

@[simp]
lemma diffContent_adjacentSwap {N n : ℕ} (k : Fin n) (d : RhythmDiff N n) :
    diffContent (adjacentSwap k d) = diffContent d := by
  rw [diffContent_def, diffContent_def, adjacentSwap_def, ← Multiset.map_map]
  have hperm : Finset.univ.val.map (Equiv.swap k (addInt k 1)) = Finset.univ.val := by
    simp
  rw [hperm]

/-- The multiset content $Cont(\boldsymbol{D})$ of a marked difference $\boldsymbol{D} \in
m\mathbf{D}_N^n$, defined as the content of its difference part. -/
def markedDiffContent {N n : ℕ} (D : MarkedDiff N n) : Multiset (Fin N) :=
  diffContent D.2

/-- Definitional unfolding of `Papers.arxiv_2209_02868.markedDiffContent`. -/
lemma markedDiffContent_def {N n : ℕ} (D : MarkedDiff N n) :
    markedDiffContent D = diffContent D.2 :=
  rfl

@[simp, grind =]
lemma markedDiffContent_mk {N n : ℕ} (k : Fin n) (d : RhythmDiff N n) :
    markedDiffContent (k, d) = diffContent d :=
  rfl

end Content

/-! ### Maximum, minimum, width, and max-marked predicate -/

section WidthAndMaxMarked

/-- The maximum integer entry value $\max(\boldsymbol{d})$ of a difference vector
$\boldsymbol{d} \in \mathbf{D}_N^n$. -/
noncomputable def diffMax {N n : ℕ} (d : RhythmDiff N n) : ℤ :=
  sSup (Set.range (fun i : Fin n ↦ ((d.entry i).val : ℤ)))

/-- Definitional unfolding of `Papers.arxiv_2209_02868.diffMax`. -/
lemma diffMax_def {N n : ℕ} (d : RhythmDiff N n) :
    diffMax d = sSup (Set.range (fun i : Fin n ↦ ((d.entry i).val : ℤ))) :=
  rfl

/-- The minimum integer entry value $\min(\boldsymbol{d})$ of a difference vector
$\boldsymbol{d} \in \mathbf{D}_N^n$. -/
noncomputable def diffMin {N n : ℕ} (d : RhythmDiff N n) : ℤ :=
  sInf (Set.range (fun i : Fin n ↦ ((d.entry i).val : ℤ)))

/-- Definitional unfolding of `Papers.arxiv_2209_02868.diffMin`. -/
lemma diffMin_def {N n : ℕ} (d : RhythmDiff N n) :
    diffMin d = sInf (Set.range (fun i : Fin n ↦ ((d.entry i).val : ℤ))) :=
  rfl

/-- The width $w(\boldsymbol{d}) = \max(\boldsymbol{d}) - \min(\boldsymbol{d})$ of a difference
vector $\boldsymbol{d} \in \mathbf{D}_N^n$. -/
noncomputable def diffWidth {N n : ℕ} (d : RhythmDiff N n) : ℤ :=
  diffMax d - diffMin d

/-- Definitional unfolding of `Papers.arxiv_2209_02868.diffWidth`. -/
lemma diffWidth_def {N n : ℕ} (d : RhythmDiff N n) :
    diffWidth d = diffMax d - diffMin d :=
  rfl

/-- The width $w(\boldsymbol{D}) = w(\boldsymbol{d})$ of a marked difference
$\boldsymbol{D} = (k, \boldsymbol{d}) \in m\mathbf{D}_N^n$. -/
noncomputable def markedDiffWidth {N n : ℕ} (D : MarkedDiff N n) : ℤ :=
  diffWidth D.2

/-- Definitional unfolding of `Papers.arxiv_2209_02868.markedDiffWidth`. -/
lemma markedDiffWidth_def {N n : ℕ} (D : MarkedDiff N n) :
    markedDiffWidth D = diffWidth D.2 :=
  rfl

@[simp, grind =]
lemma markedDiffWidth_mk {N n : ℕ} (k : Fin n) (d : RhythmDiff N n) :
    markedDiffWidth (k, d) = diffWidth d :=
  rfl

/-- The maximum entry value $\max(\boldsymbol{D})$ of the difference part of a marked difference
$\boldsymbol{D} \in m\mathbf{D}_N^n$. -/
noncomputable def markedDiffMax {N n : ℕ} (D : MarkedDiff N n) : ℤ :=
  diffMax D.2

/-- Definitional unfolding of `Papers.arxiv_2209_02868.markedDiffMax`. -/
lemma markedDiffMax_def {N n : ℕ} (D : MarkedDiff N n) :
    markedDiffMax D = diffMax D.2 :=
  rfl

@[simp, grind =]
lemma markedDiffMax_mk {N n : ℕ} (k : Fin n) (d : RhythmDiff N n) :
    markedDiffMax (k, d) = diffMax d :=
  rfl

/-- A marked difference $\boldsymbol{D} = (k, \boldsymbol{d}) \in m\mathbf{D}_N^n$ is max-marked
if its marked entry $d_k$ equals $\max(\boldsymbol{D})$. -/
def IsMaxMarked {N n : ℕ} (D : MarkedDiff N n) : Prop :=
  ((D.2.entry D.1).val : ℤ) = markedDiffMax D

/-- Definitional unfolding of `Papers.arxiv_2209_02868.IsMaxMarked`. -/
lemma isMaxMarked_def {N n : ℕ} (D : MarkedDiff N n) :
    IsMaxMarked D = (((D.2.entry D.1).val : ℤ) = markedDiffMax D) :=
  rfl

@[simp, grind =]
lemma isMaxMarked_iff {N n : ℕ} (D : MarkedDiff N n) :
    IsMaxMarked D ↔ ((D.2.entry D.1).val : ℤ) = markedDiffMax D :=
  Iff.rfl

/-- Every entry of $\boldsymbol{d} \in \mathbf{D}_N^n$ is bounded above by
`Papers.arxiv_2209_02868.diffMax d`. -/
lemma entry_le_diffMax {N n : ℕ} (d : RhythmDiff N n) (i : Fin n) :
    ((d.entry i).val : ℤ) ≤ diffMax d :=
  le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self i)

/-- Every entry of $\boldsymbol{d} \in \mathbf{D}_N^n$ is bounded below by
`Papers.arxiv_2209_02868.diffMin d`. -/
lemma diffMin_le_entry {N n : ℕ} (d : RhythmDiff N n) (i : Fin n) :
    diffMin d ≤ ((d.entry i).val : ℤ) :=
  csInf_le (Set.finite_range _).bddBelow (Set.mem_range_self i)

/-- When $1 \le n$, some entry of $\boldsymbol{d} \in \mathbf{D}_N^n$ attains
`Papers.arxiv_2209_02868.diffMax d`. -/
lemma exists_entry_eq_diffMax {N n : ℕ} (hn : 1 ≤ n) (d : RhythmDiff N n) :
    ∃ i : Fin n, ((d.entry i).val : ℤ) = diffMax d := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hne : (Set.range (fun i : Fin n ↦ ((d.entry i).val : ℤ))).Nonempty :=
    ⟨((d.entry i₀).val : ℤ), Set.mem_range_self i₀⟩
  exact Int.csSup_mem hne (Set.finite_range _).bddAbove

/-- When $1 \le n$, some entry of $\boldsymbol{d} \in \mathbf{D}_N^n$ attains
`Papers.arxiv_2209_02868.diffMin d`. -/
lemma exists_entry_eq_diffMin {N n : ℕ} (hn : 1 ≤ n) (d : RhythmDiff N n) :
    ∃ i : Fin n, ((d.entry i).val : ℤ) = diffMin d := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hne : (Set.range (fun i : Fin n ↦ ((d.entry i).val : ℤ))).Nonempty :=
    ⟨((d.entry i₀).val : ℤ), Set.mem_range_self i₀⟩
  exact Int.csInf_mem hne (Set.finite_range _).bddBelow

/-- When $1 \le n$, the width `Papers.arxiv_2209_02868.diffWidth d` is nonnegative. -/
lemma diffWidth_nonneg {N n : ℕ} (hn : 1 ≤ n) (d : RhythmDiff N n) :
    0 ≤ diffWidth d := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hmin := diffMin_le_entry d i₀
  have hmax := entry_le_diffMax d i₀
  rw [diffWidth_def]
  omega

/-- For $1 \le n$, the width `Papers.arxiv_2209_02868.diffWidth d` is at most $c$ if and only
if every pair of entries differs by at most $c$ in absolute value. -/
lemma diffWidth_le_iff {N n : ℕ} (hn : 1 ≤ n) (d : RhythmDiff N n) {c : ℤ} :
    diffWidth d ≤ c ↔ ∀ i j : Fin n, |((d.entry i).val : ℤ) - ((d.entry j).val : ℤ)| ≤ c := by
  constructor
  · intro hw i j
    rw [diffWidth_def] at hw
    have hi_le := entry_le_diffMax d i
    have hi_ge := diffMin_le_entry d i
    have hj_le := entry_le_diffMax d j
    have hj_ge := diffMin_le_entry d j
    rw [abs_le]
    omega
  · intro h
    obtain ⟨i, hi⟩ := exists_entry_eq_diffMax hn d
    obtain ⟨j, hj⟩ := exists_entry_eq_diffMin hn d
    rw [diffWidth_def, ← hi, ← hj]
    exact (le_abs_self _).trans (h i j)

/-- When `Papers.arxiv_2209_02868.diffWidth d ≤ 1`, every entry of $\boldsymbol{d}$ equals
`Papers.arxiv_2209_02868.diffMax d` or `Papers.arxiv_2209_02868.diffMax d - 1`. -/
lemma entry_eq_diffMax_or_sub_one_of_diffWidth_le_one {N n : ℕ} (d : RhythmDiff N n)
    (hw : diffWidth d ≤ 1) (i : Fin n) :
    ((d.entry i).val : ℤ) = diffMax d ∨ ((d.entry i).val : ℤ) = diffMax d - 1 := by
  rw [diffWidth_def] at hw
  have hmin := diffMin_le_entry d i
  have hmax := entry_le_diffMax d i
  omega

/-- When $1 \le n$, if every entry of $\boldsymbol{d} \in \mathbf{D}_N^n$ belongs to $\{M - 1, M\}$
for some integer $M$, then `Papers.arxiv_2209_02868.diffWidth d ≤ 1`. -/
lemma diffWidth_le_one_of_mem_pair {N n : ℕ} (hn : 1 ≤ n) (d : RhythmDiff N n) (M : ℤ)
    (h : ∀ i : Fin n, ((d.entry i).val : ℤ) = M ∨ ((d.entry i).val : ℤ) = M - 1) :
    diffWidth d ≤ 1 := by
  obtain ⟨i, hi⟩ := exists_entry_eq_diffMax hn d
  obtain ⟨j, hj⟩ := exists_entry_eq_diffMin hn d
  rw [diffWidth_def, ← hi, ← hj]
  rcases h i with hiM | hiM <;> rcases h j with hjM | hjM <;> omega

private lemma range_coe_entry_eq_of_diffContent_eq {N n : ℕ} {d₁ d₂ : RhythmDiff N n}
    (h : diffContent d₁ = diffContent d₂) :
    Set.range (fun i : Fin n ↦ ((d₁.entry i).val : ℤ)) =
      Set.range (fun i : Fin n ↦ ((d₂.entry i).val : ℤ)) := by
  ext z
  simp only [Set.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    have hmem : d₁.entry i ∈ diffContent d₂ := by
      rw [← h, mem_diffContent_iff]
      exact ⟨i, rfl⟩
    rw [mem_diffContent_iff] at hmem
    obtain ⟨j, hj⟩ := hmem
    exact ⟨j, by rw [hj]⟩
  · rintro ⟨i, rfl⟩
    have hmem : d₂.entry i ∈ diffContent d₁ := by
      rw [h, mem_diffContent_iff]
      exact ⟨i, rfl⟩
    rw [mem_diffContent_iff] at hmem
    obtain ⟨j, hj⟩ := hmem
    exact ⟨j, by rw [hj]⟩

/-- Two difference vectors with the same multiset content have equal maxima. -/
lemma diffMax_eq_of_diffContent_eq {N n : ℕ} {d₁ d₂ : RhythmDiff N n}
    (h : diffContent d₁ = diffContent d₂) : diffMax d₁ = diffMax d₂ := by
  rw [diffMax_def, diffMax_def, range_coe_entry_eq_of_diffContent_eq h]

/-- Two difference vectors with the same multiset content have equal minima. -/
lemma diffMin_eq_of_diffContent_eq {N n : ℕ} {d₁ d₂ : RhythmDiff N n}
    (h : diffContent d₁ = diffContent d₂) : diffMin d₁ = diffMin d₂ := by
  rw [diffMin_def, diffMin_def, range_coe_entry_eq_of_diffContent_eq h]

/-- Two difference vectors with the same multiset content have equal widths. -/
lemma diffWidth_eq_of_diffContent_eq {N n : ℕ} {d₁ d₂ : RhythmDiff N n}
    (h : diffContent d₁ = diffContent d₂) : diffWidth d₁ = diffWidth d₂ := by
  rw [diffWidth_def, diffWidth_def, diffMax_eq_of_diffContent_eq h, diffMin_eq_of_diffContent_eq h]

@[simp]
lemma diffMax_adjacentSwap {N n : ℕ} (k : Fin n) (d : RhythmDiff N n) :
    diffMax (adjacentSwap k d) = diffMax d :=
  diffMax_eq_of_diffContent_eq (diffContent_adjacentSwap k d)

@[simp]
lemma diffMin_adjacentSwap {N n : ℕ} (k : Fin n) (d : RhythmDiff N n) :
    diffMin (adjacentSwap k d) = diffMin d :=
  diffMin_eq_of_diffContent_eq (diffContent_adjacentSwap k d)

@[simp]
lemma diffWidth_adjacentSwap {N n : ℕ} (k : Fin n) (d : RhythmDiff N n) :
    diffWidth (adjacentSwap k d) = diffWidth d :=
  diffWidth_eq_of_diffContent_eq (diffContent_adjacentSwap k d)

end WidthAndMaxMarked

end Papers.arxiv_2209_02868
