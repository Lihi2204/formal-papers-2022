module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhuang Song, Yanying Wang, Dong Liu, "A
   nonlinear weighted anisotropic total variation regularization for electrical impedance
   tomography", arXiv:2203.00250 (v1), https://arxiv.org/abs/2203.00250. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Rat.Floor
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Neighboring-Protocol Electrode Indexing and Non-Adjacent Measurement Bijection

This module formalizes the cyclic electrode adjacency structure, the non-adjacent injection and
measurement pair relation, the row-major bijection between `Fin (E * (E - 3))` and non-adjacent
electrode pairs on `Fin E`, the corresponding 1-based electrode index formulas, and the row-index
analysis of the linearized sensitivity system from Section II of Yizhuang Song, Yanying Wang, and
Dong Liu, *"A nonlinear weighted anisotropic total variation regularization for electrical
impedance tomography"*, `arXiv:2203.00250v1`, proved under standard Lean axioms.

## Main declarations

- **Cyclic electrode adjacency (`E + 1 ≡ 1`)**:
  `Papers.«arxiv-2203.00250».nextElectrode`, `Papers.«arxiv-2203.00250».prevElectrode`,
  `Papers.«arxiv-2203.00250».nextElectrode_last`, `Papers.«arxiv-2203.00250».nextElectrode_of_lt`,
  `Papers.«arxiv-2203.00250».nextElectrode_ne_self`,
  `Papers.«arxiv-2203.00250».prevElectrode_nextElectrode`,
  `Papers.«arxiv-2203.00250».nextElectrode_prevElectrode`,
  `Papers.«arxiv-2203.00250».nextElectrodeEquiv`,
  `Papers.«arxiv-2203.00250».sum_sub_nextElectrode`.
- **Non-adjacent electrode pairs and `E * (E - 3)` row-major equivalence**:
  `Papers.«arxiv-2203.00250».IsNonAdjacentPair`,
  `Papers.«arxiv-2203.00250».IsNonAdjacentPair.symm`,
  `Papers.«arxiv-2203.00250».isNonAdjacentPair_comm`,
  `Papers.«arxiv-2203.00250».isNonAdjacentPair_irrefl`,
  `Papers.«arxiv-2203.00250».isNonAdjacentPair_iff_exists_offset`,
  `Papers.«arxiv-2203.00250».nonAdjacentPair`,
  `Papers.«arxiv-2203.00250».nonAdjacentPair_isNonAdjacentPair`,
  `Papers.«arxiv-2203.00250».nonAdjacentIndex`,
  `Papers.«arxiv-2203.00250».nonAdjacentPairEquiv`,
  `Papers.«arxiv-2203.00250».card_nonAdjacentPairs`,
  `Papers.«arxiv-2203.00250».card_nonAdjacentPairs_16`.
- **Repaired 1-based sensitivity row-index formulas**:
  `Papers.«arxiv-2203.00250».repairedInjectionIdx`,
  `Papers.«arxiv-2203.00250».repairedMeasurementIdx`,
  `Papers.«arxiv-2203.00250».repairedInjectionIdx_mem_Icc`,
  `Papers.«arxiv-2203.00250».repairedMeasurementIdx_mem_Icc`,
  `Papers.«arxiv-2203.00250».repairedIdx_toFin_eq_nonAdjacentPair`.
- **Printed Section II sensitivity row-index analysis**:
  `Papers.«arxiv-2203.00250».printedInjectionIdx`,
  `Papers.«arxiv-2203.00250».printedMeasurementIdx`,
  `Papers.«arxiv-2203.00250».strictLtInt`,
  `Papers.«arxiv-2203.00250».strictLtInt_spec`,
  `Papers.«arxiv-2203.00250».repairedMeasurementIdx_16_eq_mod_printedMeasurementIdx`,
  `Papers.«arxiv-2203.00250».printedInjectionIdx_const_one_sectionVB`,
  `Papers.«arxiv-2203.00250».printedMeasurementIdx_out_of_range_sectionVB`,
  `Papers.«arxiv-2203.00250».strictLtInt_at_first_row_zero`.

## Source correspondence

Corresponds to Section II of `arXiv:2203.00250v1` (`tbme_weighted_anisotropicTV_20220301.tex`):
- Neighboring injection protocol on electrode pairs `(ℰ_j, ℰ_{j+1})` for `j = 1, …, E` with
  cyclic wraparound `E + 1 ≡ 1` (Section II, line 180):
  `nextElectrode`, `prevElectrode`, `nextElectrode_last`, `nextElectrodeEquiv`,
  `sum_sub_nextElectrode`.
- Non-adjacent measurement index condition `i ∈ {1, …, E} \ {j - 1, j, j + 1}` and total data
  dimension `E × (E - 3)` (Section II, lines 194 and 198):
  `IsNonAdjacentPair`, `isNonAdjacentPair_iff_exists_offset`, `nonAdjacentPairEquiv`,
  `card_nonAdjacentPairs`, `card_nonAdjacentPairs_16`.
- Row-to-pair indexing of the `E(E - 3) × N` sensitivity system `\eqref{eq:sensitivity}`
  (Section II, lines 210–215):
  `nonAdjacentPair`, `repairedInjectionIdx`, `repairedMeasurementIdx`,
  `repairedIdx_toFin_eq_nonAdjacentPair`.

## Formalization notes

In Section II (`tbme_weighted_anisotropicTV_20220301.tex`, lines 213–215), beneath
`\eqref{eq:sensitivity}`, the sensitivity row-to-pair formulas for `p = 1, …, E(E - 3)` are
printed as `m = [(p - 1) / (N - 3)] + 1` and `n = p - 12[(p - 1) / (N - 3)] + 2`, with `[·]`
described in prose as *"the largest integer less than `·`"*:
1. Replacing `E - 3` by the finite-element mesh count `N - 3` makes `m = 1` identically across all
   `p ∈ {1, …, 208}` under the Section V-B 2D parameters `E = 16`, `N = 1024`
   (`printedInjectionIdx_const_one_sectionVB`), never visiting injection pairs `2, …, 16`.
2. In the formula for `n`, substituting `r = (p - 1) - 13 q` into `m + 2 + r` for `E = 16` yields
   the unwrapped expression `p - 12 q + 2` without cyclic reduction modulo `E`, producing out-of-
   range indices such as `n = 17` at `p = 15` and `n = 210` at `p = 208` when `N = 1024`, and
   `n = 30 > 16` at `p = 208` even when `N - 3` is replaced by `E - 3 = 13`
   (`printedMeasurementIdx_out_of_range_sectionVB`,
   `repairedMeasurementIdx_16_eq_mod_printedMeasurementIdx`).
3. Interpreting `[x]` literally as the largest integer strictly less than `x` (`strictLtInt`)
   gives `[0] + 1 = 0 ∉ {1, …, 16}` at the first row `p = 1` (`strictLtInt_at_first_row_zero`),
   whereas standard floor division `⌊(p - 1) / (E - 3)⌋` (`repairedInjectionIdx`,
   `repairedMeasurementIdx`) maps `{1, …, E(E - 3)}` bijectively onto all `E(E - 3)` non-adjacent
   1-based electrode pairs (`repairedIdx_toFin_eq_nonAdjacentPair`).
-/

public section

namespace Papers.arxiv_2203_00250

/-! ### 1. Cyclic Electrode Adjacency -/

/-- Cyclic successor of an electrode index on an `E`-electrode array, sending the last electrode
`E - 1` back to `0`. -/
def nextElectrode {E : ℕ} [NeZero E] (j : Fin E) : Fin E :=
  ⟨(j.1 + 1) % E, Nat.mod_lt _ (NeZero.pos E)⟩

/-- Unapplied definitional unfolding of `nextElectrode`. -/
theorem nextElectrode_def {E : ℕ} [NeZero E] :
    nextElectrode (E := E) = fun j ↦ ⟨(j.1 + 1) % E, Nat.mod_lt _ (NeZero.pos E)⟩ := by
  rfl

/-- Underlying natural-number coordinate of `nextElectrode`. -/
@[simp, grind =]
theorem val_nextElectrode {E : ℕ} [NeZero E] (j : Fin E) :
    (nextElectrode j).1 = (j.1 + 1) % E := by
  rfl

/-- Cyclic wraparound at the final electrode: when `j.1 + 1 = E`, `nextElectrode j` wraps around
to electrode `0`. -/
theorem nextElectrode_last {E : ℕ} [NeZero E] {j : Fin E} (hj : j.1 + 1 = E) :
    nextElectrode j = ⟨0, NeZero.pos E⟩ := by
  ext
  simp [hj]

/-- Away from the wraparound boundary, `nextElectrode` increments the electrode index by `1`. -/
theorem nextElectrode_of_lt {E : ℕ} [NeZero E] {j : Fin E} (hj : j.1 + 1 < E) :
    (nextElectrode j).1 = j.1 + 1 := by
  simp [Nat.mod_eq_of_lt hj]

/-- Fin-valued form of `nextElectrode_of_lt` below the wraparound boundary. -/
theorem nextElectrode_eq_of_lt {E : ℕ} [NeZero E] {j : Fin E} (hj : j.1 + 1 < E) :
    nextElectrode j = ⟨j.1 + 1, hj⟩ := by
  ext
  exact nextElectrode_of_lt hj

private lemma add_mod_eq_ite {E a b : ℕ} (ha : a < E) (hb : b < E) :
    (a + b) % E = if a + b < E then a + b else a + b - E := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- On any array with at least two electrodes, no electrode equals its cyclic successor. -/
theorem nextElectrode_ne_self {E : ℕ} [NeZero E] (hE : 2 ≤ E) (j : Fin E) :
    nextElectrode j ≠ j := by
  intro h
  have hj : j.1 < E := j.2
  have hval : (j.1 + 1) % E = j.1 := by
    simpa only [val_nextElectrode] using congrArg Fin.val h
  rw [add_mod_eq_ite hj (by omega)] at hval
  split_ifs at hval <;> omega

/-- Cyclic predecessor of an electrode index on an `E`-electrode array, sending electrode `0` to
`E - 1`. -/
def prevElectrode {E : ℕ} [NeZero E] (j : Fin E) : Fin E :=
  ⟨(j.1 + E - 1) % E, Nat.mod_lt _ (NeZero.pos E)⟩

/-- Unapplied definitional unfolding of `prevElectrode`. -/
theorem prevElectrode_def {E : ℕ} [NeZero E] :
    prevElectrode (E := E) = fun j ↦ ⟨(j.1 + E - 1) % E, Nat.mod_lt _ (NeZero.pos E)⟩ := by
  rfl

/-- Underlying natural-number coordinate of `prevElectrode`. -/
@[simp, grind =]
theorem val_prevElectrode {E : ℕ} [NeZero E] (j : Fin E) :
    (prevElectrode j).1 = (j.1 + E - 1) % E := by
  rfl

/-- At electrode `0`, `prevElectrode` wraps around to `E - 1`. -/
theorem prevElectrode_zero {E : ℕ} [NeZero E] {j : Fin E} (hj : j.1 = 0) :
    (prevElectrode j).1 = E - 1 := by
  have hpos : 0 < E := NeZero.pos E
  simp [hj, Nat.mod_eq_of_lt (by omega : E - 1 < E)]

/-- At any positive electrode index, `prevElectrode` decrements the index by `1`. -/
theorem prevElectrode_of_pos {E : ℕ} [NeZero E] {j : Fin E} (hj : 0 < j.1) :
    (prevElectrode j).1 = j.1 - 1 := by
  have hrew : j.1 + E - 1 = (j.1 - 1) + E := by omega
  rw [val_prevElectrode, hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- On any array with at least two electrodes, no electrode equals its cyclic predecessor. -/
theorem prevElectrode_ne_self {E : ℕ} [NeZero E] (hE : 2 ≤ E) (j : Fin E) :
    prevElectrode j ≠ j := by
  intro h
  have hj : j.1 < E := j.2
  have hval : (j.1 + E - 1) % E = j.1 := by
    simpa only [val_prevElectrode] using congrArg Fin.val h
  have hrew : j.1 + E - 1 = j.1 + (E - 1) := by omega
  rw [hrew, add_mod_eq_ite hj (by omega)] at hval
  split_ifs at hval <;> omega

/-- On any array with at least three electrodes, the cyclic predecessor and cyclic successor of an
electrode are distinct. -/
theorem prevElectrode_ne_nextElectrode {E : ℕ} [NeZero E] (hE : 3 ≤ E) (j : Fin E) :
    prevElectrode j ≠ nextElectrode j := by
  intro h
  have hj : j.1 < E := j.2
  have hval : (j.1 + E - 1) % E = (j.1 + 1) % E := by
    simpa only [val_prevElectrode, val_nextElectrode] using congrArg Fin.val h
  have hrew : j.1 + E - 1 = j.1 + (E - 1) := by omega
  rw [hrew, add_mod_eq_ite hj (by omega), add_mod_eq_ite hj (by omega)] at hval
  split_ifs at hval <;> omega

/-- `prevElectrode` is a left inverse to `nextElectrode`. -/
@[simp, grind =]
theorem prevElectrode_nextElectrode {E : ℕ} [NeZero E] (j : Fin E) :
    prevElectrode (nextElectrode j) = j := by
  have hpos : 0 < E := NeZero.pos E
  ext
  simp only [val_prevElectrode, val_nextElectrode]
  by_cases hE1 : E = 1
  · subst hE1
    omega
  · rw [add_mod_eq_ite j.2 (by omega)]
    split_ifs with hlt
    · have hrew : j.1 + 1 + E - 1 = j.1 + E := by omega
      rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
    · have hrew : j.1 + 1 - E + E - 1 = E - 1 := by omega
      rw [hrew, Nat.mod_eq_of_lt (by omega)]
      omega

/-- `nextElectrode` is a right inverse to `prevElectrode`. -/
@[simp, grind =]
theorem nextElectrode_prevElectrode {E : ℕ} [NeZero E] (j : Fin E) :
    nextElectrode (prevElectrode j) = j := by
  have hpos : 0 < E := NeZero.pos E
  ext
  simp only [val_nextElectrode, val_prevElectrode]
  have hrew : j.1 + E - 1 = j.1 + (E - 1) := by omega
  rw [hrew, add_mod_eq_ite j.2 (by omega)]
  split_ifs with hlt
  · have hj0 : j.1 = 0 := by omega
    have hsum : j.1 + (E - 1) + 1 = E := by omega
    rw [hsum, Nat.mod_self, hj0]
  · have hsum : j.1 + (E - 1) - E + 1 = j.1 := by omega
    rw [hsum, Nat.mod_eq_of_lt j.2]

/-- Cyclic shift equivalence on `Fin E` induced by `nextElectrode` and `prevElectrode`. -/
def nextElectrodeEquiv (E : ℕ) [NeZero E] : Fin E ≃ Fin E where
  toFun := nextElectrode
  invFun := prevElectrode
  left_inv := prevElectrode_nextElectrode
  right_inv := nextElectrode_prevElectrode

/-- Forward evaluation of `nextElectrodeEquiv`. -/
@[simp, grind =]
theorem nextElectrodeEquiv_apply {E : ℕ} [NeZero E] (j : Fin E) :
    nextElectrodeEquiv E j = nextElectrode j := by
  rfl

/-- Inverse evaluation of `nextElectrodeEquiv`. -/
@[simp, grind =]
theorem nextElectrodeEquiv_symm_apply {E : ℕ} [NeZero E] (j : Fin E) :
    (nextElectrodeEquiv E).symm j = prevElectrode j := by
  rfl

/-- Reindexing a finite sum over `Fin E` along `nextElectrode` preserves the sum. -/
theorem sum_nextElectrode {E : ℕ} [NeZero E] {M : Type*} [AddCommMonoid M] (f : Fin E → M) :
    ∑ i : Fin E, f (nextElectrode i) = ∑ i : Fin E, f i :=
  Equiv.sum_comp (nextElectrodeEquiv E) f

/-- Telescoping cyclic difference identity: summing `f i - f (nextElectrode i)` around all `E`
electrodes yields `0`. -/
theorem sum_sub_nextElectrode {E : ℕ} [NeZero E] {G : Type*} [AddCommGroup G] (f : Fin E → G) :
    ∑ i : Fin E, (f i - f (nextElectrode i)) = 0 := by
  rw [Finset.sum_sub_distrib, sum_nextElectrode, sub_self]

/-! ### 2. Non-Adjacent Electrode Pairs and `E * (E - 3)` Row-Major Equivalence -/

/-- Non-adjacency relation between an injection pair `(j, nextElectrode j)` and a measurement pair
`(i, nextElectrode i)`: the two electrode pairs share no common electrode, i.e.,
`i ∉ {prevElectrode j, j, nextElectrode j}`. -/
def IsNonAdjacentPair {E : ℕ} [NeZero E] (j i : Fin E) : Prop :=
  i ≠ prevElectrode j ∧ i ≠ j ∧ i ≠ nextElectrode j

/-- Unapplied definitional unfolding of `IsNonAdjacentPair`. -/
theorem isNonAdjacentPair_def {E : ℕ} [NeZero E] :
    IsNonAdjacentPair (E := E) = fun j i ↦ i ≠ prevElectrode j ∧ i ≠ j ∧ i ≠ nextElectrode j := by
  rfl

/-- Pointwise characterization of `IsNonAdjacentPair`. -/
@[simp, grind =]
theorem isNonAdjacentPair_iff {E : ℕ} [NeZero E] {j i : Fin E} :
    IsNonAdjacentPair j i ↔ i ≠ prevElectrode j ∧ i ≠ j ∧ i ≠ nextElectrode j := by
  rfl

/-- Decidability of `IsNonAdjacentPair`. -/
instance instDecidableRelIsNonAdjacentPair {E : ℕ} [NeZero E] :
    DecidableRel (IsNonAdjacentPair (E := E)) :=
  fun j i ↦ inferInstanceAs (Decidable (i ≠ prevElectrode j ∧ i ≠ j ∧ i ≠ nextElectrode j))

/-- Non-adjacency of neighboring electrode pairs is symmetric. -/
@[symm]
theorem IsNonAdjacentPair.symm {E : ℕ} [NeZero E] {j i : Fin E} (h : IsNonAdjacentPair j i) :
    IsNonAdjacentPair i j := by
  rcases h with ⟨hprev, hne, hnext⟩
  refine ⟨?_, hne.symm, ?_⟩
  · intro hij
    apply hnext
    simp [hij]
  · intro hij
    apply hprev
    simp [hij]

/-- Symmetric equivalence form of `IsNonAdjacentPair`. -/
theorem isNonAdjacentPair_comm {E : ℕ} [NeZero E] {j i : Fin E} :
    IsNonAdjacentPair j i ↔ IsNonAdjacentPair i j :=
  ⟨IsNonAdjacentPair.symm, IsNonAdjacentPair.symm⟩

/-- Non-adjacency of neighboring electrode pairs is irreflexive. -/
theorem isNonAdjacentPair_irrefl {E : ℕ} [NeZero E] (j : Fin E) :
    ¬ IsNonAdjacentPair j j := by
  simp

private lemma cyclic_dist_lt {E : ℕ} (j i : Fin E) :
    (i.1 + E - j.1) % E < E :=
  Nat.mod_lt _ j.pos

private lemma cyclic_dist_eq_ite {E : ℕ} (j i : Fin E) :
    (i.1 + E - j.1) % E = if j.1 ≤ i.1 then i.1 - j.1 else i.1 + E - j.1 := by
  split_ifs with h
  · have hrew : i.1 + E - j.1 = (i.1 - j.1) + E := by omega
    rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma add_cyclic_dist_mod {E : ℕ} (j i : Fin E) :
    (j.1 + (i.1 + E - j.1) % E) % E = i.1 := by
  have hj : j.1 < E := j.2
  have hi : i.1 < E := i.2
  rw [cyclic_dist_eq_ite, add_mod_eq_ite hj (by split_ifs <;> omega)]
  split_ifs <;> omega

private lemma cyclic_dist_add_mod {E : ℕ} (j : Fin E) {d : ℕ} (hd : d < E) :
    ((j.1 + d) % E + E - j.1) % E = d := by
  have hj : j.1 < E := j.2
  let i : Fin E := ⟨(j.1 + d) % E, Nat.mod_lt _ j.pos⟩
  change (i.1 + E - j.1) % E = d
  rw [cyclic_dist_eq_ite]
  have hi : i.1 = if j.1 + d < E then j.1 + d else j.1 + d - E := add_mod_eq_ite hj hd
  split_ifs at hi ⊢ <;> omega

/-- Modular offset characterization of non-adjacent electrode pairs: for `4 ≤ E`, electrode `i` is
non-adjacent to `j` if and only if `i` lies at cyclic forward offset `2 + r` from `j` for some
`r : Fin (E - 3)`. -/
theorem isNonAdjacentPair_iff_exists_offset {E : ℕ} [NeZero E] (hE : 4 ≤ E) (j i : Fin E) :
    IsNonAdjacentPair j i ↔
      ∃ r : Fin (E - 3), i = ⟨(j.1 + 2 + r.1) % E, Nat.mod_lt _ (by omega)⟩ := by
  constructor
  · intro h
    rcases h with ⟨hprev, hne, hnext⟩
    set d := (i.1 + E - j.1) % E
    have hd_lt : d < E := cyclic_dist_lt j i
    have hd_restore : (j.1 + d) % E = i.1 := add_cyclic_dist_mod j i
    have hd_ne_zero : d ≠ 0 := by
      intro hd0
      apply hne
      ext
      simpa [hd0, Nat.mod_eq_of_lt j.2] using hd_restore.symm
    have hd_ne_one : d ≠ 1 := by
      intro hd1
      apply hnext
      ext
      simpa [hd1] using hd_restore.symm
    have hd_ne_last : d ≠ E - 1 := by
      intro hdl
      apply hprev
      ext
      have hrew : j.1 + (E - 1) = j.1 + E - 1 := by omega
      simpa [hdl, hrew] using hd_restore.symm
    refine ⟨⟨d - 2, by omega⟩, ?_⟩
    ext
    have hsum : j.1 + 2 + (d - 2) = j.1 + d := by omega
    simpa [hsum] using hd_restore.symm
  · rintro ⟨r, rfl⟩
    have hj : j.1 < E := j.2
    have hr : r.1 < E - 3 := r.2
    have hd_lt : 2 + r.1 < E := by omega
    have hassoc : j.1 + 2 + r.1 = j.1 + (2 + r.1) := by omega
    rw [isNonAdjacentPair_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro hp
      have hval : (j.1 + 2 + r.1) % E = (j.1 + E - 1) % E := by
        simpa only [val_prevElectrode] using congrArg Fin.val hp
      have hrew : j.1 + E - 1 = j.1 + (E - 1) := by omega
      rw [hassoc, hrew, add_mod_eq_ite hj hd_lt, add_mod_eq_ite hj (by omega)] at hval
      split_ifs at hval <;> omega
    · intro h0
      have hval : (j.1 + 2 + r.1) % E = j.1 := congrArg Fin.val h0
      rw [hassoc, add_mod_eq_ite hj hd_lt] at hval
      split_ifs at hval <;> omega
    · intro hn
      have hval : (j.1 + 2 + r.1) % E = (j.1 + 1) % E := by
        simpa only [val_nextElectrode] using congrArg Fin.val hn
      rw [hassoc, add_mod_eq_ite hj hd_lt, add_mod_eq_ite hj (by omega)] at hval
      split_ifs at hval <;> omega

/-- Row-major decoding of a flat measurement index `p : Fin (E * (E - 3))` into its `(j, i)`
injection and measurement electrode pair for `4 ≤ E`. -/
def nonAdjacentPair {E : ℕ} (hE : 4 ≤ E) (p : Fin (E * (E - 3))) : Fin E × Fin E :=
  let j : Fin E := ⟨p.1 / (E - 3), (Nat.div_lt_iff_lt_mul (by omega)).mpr p.2⟩
  let r : ℕ := p.1 % (E - 3)
  let i : Fin E := ⟨(j.1 + 2 + r) % E, Nat.mod_lt _ (by omega)⟩
  (j, i)

/-- Unapplied definitional unfolding of `nonAdjacentPair`. -/
theorem nonAdjacentPair_def {E : ℕ} (hE : 4 ≤ E) :
    nonAdjacentPair hE = fun p ↦
      (⟨p.1 / (E - 3), (Nat.div_lt_iff_lt_mul (by omega)).mpr p.2⟩,
       ⟨(p.1 / (E - 3) + 2 + p.1 % (E - 3)) % E, Nat.mod_lt _ (by omega)⟩) := by
  rfl

/-- Injection electrode coordinate of `nonAdjacentPair`. -/
@[simp, grind =]
theorem fst_nonAdjacentPair {E : ℕ} (hE : 4 ≤ E) (p : Fin (E * (E - 3))) :
    (nonAdjacentPair hE p).1 = ⟨p.1 / (E - 3), (Nat.div_lt_iff_lt_mul (by omega)).mpr p.2⟩ := by
  rfl

/-- Measurement electrode coordinate of `nonAdjacentPair`. -/
@[simp, grind =]
theorem snd_nonAdjacentPair {E : ℕ} (hE : 4 ≤ E) (p : Fin (E * (E - 3))) :
    (nonAdjacentPair hE p).2 =
      ⟨(p.1 / (E - 3) + 2 + p.1 % (E - 3)) % E, Nat.mod_lt _ (by omega)⟩ := by
  rfl

/-- Every pair decoded by `nonAdjacentPair` satisfies `IsNonAdjacentPair`. -/
theorem nonAdjacentPair_isNonAdjacentPair {E : ℕ} [NeZero E] (hE : 4 ≤ E)
    (p : Fin (E * (E - 3))) :
    IsNonAdjacentPair (nonAdjacentPair hE p).1 (nonAdjacentPair hE p).2 := by
  rw [isNonAdjacentPair_iff_exists_offset hE]
  exact ⟨⟨p.1 % (E - 3), Nat.mod_lt _ (by omega)⟩, rfl⟩

/-- Relative cyclic offset `((i - j) mod E) - 2` of a measurement electrode `i` from an injection
electrode `j`. -/
def nonAdjacentOffset {E : ℕ} (j i : Fin E) : ℕ :=
  (i.1 + E - j.1) % E - 2

/-- Unapplied definitional unfolding of `nonAdjacentOffset`. -/
theorem nonAdjacentOffset_def {E : ℕ} :
    nonAdjacentOffset (E := E) = fun j i ↦ (i.1 + E - j.1) % E - 2 := by
  rfl

/-- Pointwise evaluation of `nonAdjacentOffset`. -/
@[simp, grind =]
theorem nonAdjacentOffset_apply {E : ℕ} (j i : Fin E) :
    nonAdjacentOffset j i = (i.1 + E - j.1) % E - 2 := by
  rfl

/-- For any non-adjacent pair `(j, i)` with `4 ≤ E`, `nonAdjacentOffset j i < E - 3` and adding
`2 + nonAdjacentOffset j i` modulo `E` recovers `i`. -/
theorem nonAdjacentOffset_spec {E : ℕ} [NeZero E] (hE : 4 ≤ E) {j i : Fin E}
    (h : IsNonAdjacentPair j i) :
    nonAdjacentOffset j i < E - 3 ∧ (j.1 + 2 + nonAdjacentOffset j i) % E = i.1 := by
  obtain ⟨r, rfl⟩ := (isNonAdjacentPair_iff_exists_offset hE j i).mp h
  have hr : r.1 < E - 3 := r.2
  have hassoc : j.1 + 2 + r.1 = j.1 + (2 + r.1) := by omega
  have hdist : (((j.1 + 2 + r.1) % E) + E - j.1) % E = 2 + r.1 := by
    rw [hassoc]
    exact cyclic_dist_add_mod j (by omega)
  have hoff : ((((j.1 + 2 + r.1) % E) + E - j.1) % E) - 2 = r.1 := by omega
  refine ⟨?_, ?_⟩
  · simp [nonAdjacentOffset_apply, hoff, hr]
  · simp [nonAdjacentOffset_apply, hoff]

private lemma nonAdjacentIndex_lt {E : ℕ} [NeZero E] (hE : 4 ≤ E)
    (pair : {pair : Fin E × Fin E // IsNonAdjacentPair pair.1 pair.2}) :
    pair.1.1.1 * (E - 3) + nonAdjacentOffset pair.1.1 pair.1.2 < E * (E - 3) := by
  have hj : pair.1.1.1 < E := pair.1.1.2
  have hoff : nonAdjacentOffset pair.1.1 pair.1.2 < E - 3 :=
    (nonAdjacentOffset_spec hE pair.2).1
  have hle : pair.1.1.1 + 1 ≤ E := by omega
  calc
    pair.1.1.1 * (E - 3) + nonAdjacentOffset pair.1.1 pair.1.2
        < pair.1.1.1 * (E - 3) + (E - 3) := by omega
    _ = (pair.1.1.1 + 1) * (E - 3) := by ring
    _ ≤ E * (E - 3) := Nat.mul_le_mul_right (E - 3) hle

/-- Inverse row-major encoding sending a non-adjacent electrode pair `(j, i)` to its flat index in
`Fin (E * (E - 3))`. -/
def nonAdjacentIndex {E : ℕ} [NeZero E] (hE : 4 ≤ E)
    (pair : {pair : Fin E × Fin E // IsNonAdjacentPair pair.1 pair.2}) :
    Fin (E * (E - 3)) :=
  ⟨pair.1.1.1 * (E - 3) + nonAdjacentOffset pair.1.1 pair.1.2, nonAdjacentIndex_lt hE pair⟩

/-- Unapplied definitional unfolding of `nonAdjacentIndex`. -/
theorem nonAdjacentIndex_def {E : ℕ} [NeZero E] (hE : 4 ≤ E) :
    nonAdjacentIndex hE = fun pair ↦
      ⟨pair.1.1.1 * (E - 3) + nonAdjacentOffset pair.1.1 pair.1.2, by
        have hj : pair.1.1.1 < E := pair.1.1.2
        have hoff : nonAdjacentOffset pair.1.1 pair.1.2 < E - 3 :=
          (nonAdjacentOffset_spec hE pair.2).1
        calc
          pair.1.1.1 * (E - 3) + nonAdjacentOffset pair.1.1 pair.1.2
              < pair.1.1.1 * (E - 3) + (E - 3) := by omega
          _ = (pair.1.1.1 + 1) * (E - 3) := by ring
          _ ≤ E * (E - 3) := Nat.mul_le_mul_right (E - 3) (by omega)⟩ := by
  rfl

/-- Underlying flat row index of `nonAdjacentIndex`. -/
@[simp, grind =]
theorem val_nonAdjacentIndex {E : ℕ} [NeZero E] (hE : 4 ≤ E)
    (pair : {pair : Fin E × Fin E // IsNonAdjacentPair pair.1 pair.2}) :
    (nonAdjacentIndex hE pair).1 =
      pair.1.1.1 * (E - 3) + nonAdjacentOffset pair.1.1 pair.1.2 := by
  rfl

/-- Explicit row-major equivalence between flat row indices `Fin (E * (E - 3))` and non-adjacent
electrode pairs `{pair : Fin E × Fin E // IsNonAdjacentPair pair.1 pair.2}` for `4 ≤ E`. -/
def nonAdjacentPairEquiv {E : ℕ} [NeZero E] (hE : 4 ≤ E) :
    Fin (E * (E - 3)) ≃ {pair : Fin E × Fin E // IsNonAdjacentPair pair.1 pair.2} where
  toFun p := ⟨nonAdjacentPair hE p, nonAdjacentPair_isNonAdjacentPair hE p⟩
  invFun := nonAdjacentIndex hE
  left_inv p := by
    ext
    simp only [val_nonAdjacentIndex, fst_nonAdjacentPair, snd_nonAdjacentPair,
      nonAdjacentOffset_apply]
    set j : Fin E := ⟨p.1 / (E - 3), (Nat.div_lt_iff_lt_mul (by omega)).mpr p.2⟩
    set r : ℕ := p.1 % (E - 3)
    have hr : r < E - 3 := Nat.mod_lt _ (by omega)
    have hassoc : j.1 + 2 + r = j.1 + (2 + r) := by omega
    have hdist : ((j.1 + 2 + r) % E + E - j.1) % E = 2 + r := by
      rw [hassoc]
      exact cyclic_dist_add_mod j (by omega)
    rw [hdist]
    have hsub : 2 + r - 2 = r := by omega
    rw [hsub]
    exact Nat.div_add_mod' p.1 (E - 3)
  right_inv pair := by
    rcases pair with ⟨⟨j, i⟩, hji⟩
    obtain ⟨hoff_lt, hoff_eq⟩ := nonAdjacentOffset_spec hE hji
    have hpos : 0 < E - 3 := by omega
    have hdiv : (j.1 * (E - 3) + nonAdjacentOffset j i) / (E - 3) = j.1 := by
      rw [Nat.mul_comm j.1 (E - 3), Nat.mul_add_div hpos, Nat.div_eq_of_lt hoff_lt, add_zero]
    have hmod : (j.1 * (E - 3) + nonAdjacentOffset j i) % (E - 3) = nonAdjacentOffset j i := by
      rw [Nat.mul_comm j.1 (E - 3), Nat.mul_add_mod, Nat.mod_eq_of_lt hoff_lt]
    apply Subtype.ext
    apply Prod.ext
    · ext
      simp only [fst_nonAdjacentPair, val_nonAdjacentIndex]
      exact hdiv
    · ext
      simp only [snd_nonAdjacentPair, val_nonAdjacentIndex]
      rw [hdiv, hmod]
      exact hoff_eq

/-- Forward evaluation of `nonAdjacentPairEquiv`. -/
@[simp, grind =]
theorem nonAdjacentPairEquiv_apply {E : ℕ} [NeZero E] (hE : 4 ≤ E) (p : Fin (E * (E - 3))) :
    nonAdjacentPairEquiv hE p =
      ⟨nonAdjacentPair hE p, nonAdjacentPair_isNonAdjacentPair hE p⟩ := by
  rfl

/-- Inverse evaluation of `nonAdjacentPairEquiv`. -/
@[simp, grind =]
theorem nonAdjacentPairEquiv_symm_apply {E : ℕ} [NeZero E] (hE : 4 ≤ E)
    (pair : {pair : Fin E × Fin E // IsNonAdjacentPair pair.1 pair.2}) :
    (nonAdjacentPairEquiv hE).symm pair = nonAdjacentIndex hE pair := by
  rfl

/-- The number of non-adjacent ordered electrode pairs in an `E`-electrode neighboring protocol
with `4 ≤ E` equals `E * (E - 3)`. -/
theorem card_nonAdjacentPairs {E : ℕ} [NeZero E] (hE : 4 ≤ E) :
    Fintype.card {pair : Fin E × Fin E // IsNonAdjacentPair pair.1 pair.2} = E * (E - 3) :=
  (Fintype.card_congr (nonAdjacentPairEquiv hE).symm).trans (Fintype.card_fin _)

/-- A 16-electrode neighboring EIT protocol produces exactly `16 * 13 = 208` non-adjacent voltage
measurements. -/
theorem card_nonAdjacentPairs_16 :
    Fintype.card {pair : Fin 16 × Fin 16 // IsNonAdjacentPair pair.1 pair.2} = 208 :=
  (card_nonAdjacentPairs (by omega)).trans (by norm_num)

/-! ### 3. Repaired 1-Based Row-to-Pair Formulas -/

/-- Repaired 1-based injection electrode index `m ∈ {1, …, E}` for 1-based sensitivity row
`p ∈ {1, …, E * (E - 3)}`. -/
def repairedInjectionIdx (E p : ℕ) : ℕ :=
  (p - 1) / (E - 3) + 1

/-- Unapplied definitional unfolding of `repairedInjectionIdx`. -/
theorem repairedInjectionIdx_def :
    repairedInjectionIdx = fun E p ↦ (p - 1) / (E - 3) + 1 := by
  rfl

/-- Pointwise evaluation of `repairedInjectionIdx`. -/
@[simp, grind =]
theorem repairedInjectionIdx_apply (E p : ℕ) :
    repairedInjectionIdx E p = (p - 1) / (E - 3) + 1 := by
  rfl

/-- Repaired 1-based measurement electrode index `n ∈ {1, …, E}` for 1-based sensitivity row
`p ∈ {1, …, E * (E - 3)}`, incorporating cyclic wraparound modulo `E`. -/
def repairedMeasurementIdx (E p : ℕ) : ℕ :=
  (repairedInjectionIdx E p + 1 + (p - 1) % (E - 3)) % E + 1

/-- Unapplied definitional unfolding of `repairedMeasurementIdx`. -/
theorem repairedMeasurementIdx_def :
    repairedMeasurementIdx =
      fun E p ↦ (repairedInjectionIdx E p + 1 + (p - 1) % (E - 3)) % E + 1 := by
  rfl

/-- Pointwise evaluation of `repairedMeasurementIdx`. -/
@[simp, grind =]
theorem repairedMeasurementIdx_apply (E p : ℕ) :
    repairedMeasurementIdx E p =
      ((p - 1) / (E - 3) + 1 + 1 + (p - 1) % (E - 3)) % E + 1 := by
  rfl

/-- For `4 ≤ E` and every 1-based row `p ∈ {1, …, E * (E - 3)}`, `repairedInjectionIdx E p` lies
in `{1, …, E}`. -/
theorem repairedInjectionIdx_mem_Icc {E p : ℕ} (hE : 4 ≤ E)
    (hp : p ∈ Finset.Icc 1 (E * (E - 3))) :
    repairedInjectionIdx E p ∈ Finset.Icc 1 E := by
  rcases Finset.mem_Icc.mp hp with ⟨hp1, hp2⟩
  rw [Finset.mem_Icc, repairedInjectionIdx_apply]
  have hlt : (p - 1) / (E - 3) < E := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  exact ⟨Nat.le_add_left 1 _, hlt⟩

/-- For any positive electrode count `0 < E` and any row index `p`, `repairedMeasurementIdx E p`
lies in `{1, …, E}` by modular wraparound. -/
theorem repairedMeasurementIdx_mem_Icc {E : ℕ} (hE : 0 < E) (p : ℕ) :
    repairedMeasurementIdx E p ∈ Finset.Icc 1 E := by
  rw [Finset.mem_Icc, repairedMeasurementIdx_apply]
  have hmod : ((p - 1) / (E - 3) + 1 + 1 + (p - 1) % (E - 3)) % E < E := Nat.mod_lt _ hE
  exact ⟨Nat.le_add_left 1 _, hmod⟩

/-- Subtracting `1` from the 1-based repaired pair `(repairedInjectionIdx, repairedMeasurementIdx)`
recovers the 0-based `Fin E × Fin E` pair `nonAdjacentPair hE ⟨p - 1, _⟩`. -/
theorem repairedIdx_toFin_eq_nonAdjacentPair {E p : ℕ} (hE : 4 ≤ E)
    (hp : p ∈ Finset.Icc 1 (E * (E - 3))) :
    (⟨repairedInjectionIdx E p - 1, by
        have := Finset.mem_Icc.mp (repairedInjectionIdx_mem_Icc hE hp); omega⟩,
     ⟨repairedMeasurementIdx E p - 1, by
        have := Finset.mem_Icc.mp (repairedMeasurementIdx_mem_Icc (by omega : 0 < E) p); omega⟩) =
      nonAdjacentPair hE ⟨p - 1, by have := Finset.mem_Icc.mp hp; omega⟩ := by
  ext <;> simp [Nat.add_assoc]

/-! ### 4. Printed Sensitivity Row-Index Formulas and Concrete Discrepancy Witnesses -/

/-- Printed 1-based injection index formula `(p - 1) / (N - 3) + 1` over `ℤ`, using integer floor
division. -/
def printedInjectionIdx (N p : ℤ) : ℤ :=
  (p - 1) / (N - 3) + 1

/-- Unapplied definitional unfolding of `printedInjectionIdx`. -/
theorem printedInjectionIdx_def :
    printedInjectionIdx = fun N p ↦ (p - 1) / (N - 3) + 1 := by
  rfl

/-- Pointwise evaluation of `printedInjectionIdx`. -/
@[simp, grind =]
theorem printedInjectionIdx_apply (N p : ℤ) :
    printedInjectionIdx N p = (p - 1) / (N - 3) + 1 := by
  rfl

/-- Printed 1-based measurement index formula `p - 12 * ((p - 1) / (N - 3)) + 2` over `ℤ`, using
integer floor division. -/
def printedMeasurementIdx (N p : ℤ) : ℤ :=
  p - 12 * ((p - 1) / (N - 3)) + 2

/-- Unapplied definitional unfolding of `printedMeasurementIdx`. -/
theorem printedMeasurementIdx_def :
    printedMeasurementIdx = fun N p ↦ p - 12 * ((p - 1) / (N - 3)) + 2 := by
  rfl

/-- Pointwise evaluation of `printedMeasurementIdx`. -/
@[simp, grind =]
theorem printedMeasurementIdx_apply (N p : ℤ) :
    printedMeasurementIdx N p = p - 12 * ((p - 1) / (N - 3)) + 2 := by
  rfl

/-- For `3 < N`, `printedInjectionIdx N p` coincides with rational floor division
`⌊(p - 1) / (N - 3)⌋ + 1`. -/
theorem printedInjectionIdx_eq_floor {N p : ℤ} (hN : 3 < N) :
    printedInjectionIdx N p = ⌊(p - 1 : ℚ) / (N - 3 : ℚ)⌋ + 1 := by
  set d : ℕ := (N - 3).toNat
  have hd : (d : ℤ) = N - 3 := Int.toNat_of_nonneg (by omega)
  have hd_rat : (d : ℚ) = (N - 3 : ℚ) := by exact_mod_cast hd
  have hsub : (p - 1 : ℚ) = ((p - 1 : ℤ) : ℚ) := by push_cast; rfl
  rw [printedInjectionIdx_apply, hsub, ← hd_rat, Rat.floor_intCast_div_natCast, hd]

/-- For `3 < N`, `printedMeasurementIdx N p` coincides with
`p - 12 * ⌊(p - 1) / (N - 3)⌋ + 2` under rational floor division. -/
theorem printedMeasurementIdx_eq_floor {N p : ℤ} (hN : 3 < N) :
    printedMeasurementIdx N p = p - 12 * ⌊(p - 1 : ℚ) / (N - 3 : ℚ)⌋ + 2 := by
  set d : ℕ := (N - 3).toNat
  have hd : (d : ℤ) = N - 3 := Int.toNat_of_nonneg (by omega)
  have hd_rat : (d : ℚ) = (N - 3 : ℚ) := by exact_mod_cast hd
  have hsub : (p - 1 : ℚ) = ((p - 1 : ℤ) : ℚ) := by push_cast; rfl
  rw [printedMeasurementIdx_apply, hsub, ← hd_rat, Rat.floor_intCast_div_natCast, hd]

/-- Literal strict-predecessor bracket `⌈q⌉ - 1`, returning the largest integer strictly less than
`q`. -/
def strictLtInt (q : ℚ) : ℤ :=
  ⌈q⌉ - 1

/-- Unapplied definitional unfolding of `strictLtInt`. -/
theorem strictLtInt_def :
    strictLtInt = fun q ↦ ⌈q⌉ - 1 := by
  rfl

/-- Pointwise evaluation of `strictLtInt`. -/
@[simp, grind =]
theorem strictLtInt_apply (q : ℚ) :
    strictLtInt q = ⌈q⌉ - 1 := by
  rfl

/-- `strictLtInt q` is strictly less than `q` and is the greatest integer with that property. -/
theorem strictLtInt_spec (q : ℚ) :
    (strictLtInt q : ℚ) < q ∧ ∀ k : ℤ, (k : ℚ) < q → k ≤ strictLtInt q := by
  rw [strictLtInt_apply]
  constructor
  · push_cast
    linarith [Int.ceil_lt_add_one q]
  · intro k hk
    have hlt : (k : ℚ) < (⌈q⌉ : ℚ) := hk.trans_le (Int.le_ceil q)
    have hk_lt : k < ⌈q⌉ := Int.cast_lt.mp hlt
    omega

/-- At any integer `z`, `strictLtInt z = z - 1`, differing by `1` from the floor `⌊(z : ℚ)⌋ = z`. -/
theorem strictLtInt_intCast (z : ℤ) :
    strictLtInt (z : ℚ) = z - 1 := by
  simp [Int.ceil_intCast]

/-- For `E = 16`, reducing `printedMeasurementIdx 16 p` modulo `16` (in 1-based indexing) recovers
`repairedMeasurementIdx 16 p` across all `p ∈ {1, …, 208}`, showing that `printedMeasurementIdx`
arises from omitting cyclic wraparound modulo `16` and writing `N - 3` in place of `E - 3 = 13`. -/
theorem repairedMeasurementIdx_16_eq_mod_printedMeasurementIdx {p : ℕ}
    (hp : p ∈ Finset.Icc 1 208) :
    (repairedMeasurementIdx 16 p : ℤ) = (printedMeasurementIdx 16 (p : ℤ) - 1) % 16 + 1 := by
  rcases Finset.mem_Icc.mp hp with ⟨hp1, hp2⟩
  simp only [repairedMeasurementIdx_apply, printedMeasurementIdx_apply]
  omega

/-- Under the 2D discretization parameters `E = 16` and `N = 1024` (`E * (E - 3) = 208`),
`printedInjectionIdx 1024 p` equals `1` for every row `p ∈ {1, …, 208}`, never visiting injection
electrodes `2, …, 16`. -/
theorem printedInjectionIdx_const_one_sectionVB :
    ∀ p ∈ Finset.Icc (1 : ℤ) 208, printedInjectionIdx 1024 p = 1 := by
  intro p hp
  rcases Finset.mem_Icc.mp hp with ⟨hp1, hp2⟩
  simp only [printedInjectionIdx_apply]
  omega

/-- Under `E = 16` and `N = 1024`, `printedMeasurementIdx 1024 p` exceeds `E = 16` already at
`p = 15` (`17`) and reaches `210` at `p = 208`; even after replacing `N - 3` with `E - 3 = 13`
(`N = 16`), `printedMeasurementIdx 16 208 = 30` exceeds `16` without modulo-`16` wraparound. -/
theorem printedMeasurementIdx_out_of_range_sectionVB :
    printedMeasurementIdx 1024 15 = 17 ∧
    printedMeasurementIdx 1024 208 = 210 ∧
    printedMeasurementIdx 16 208 = 30 ∧
    printedMeasurementIdx 1024 15 ∉ Finset.Icc (1 : ℤ) 16 ∧
    printedMeasurementIdx 1024 208 ∉ Finset.Icc (1 : ℤ) 16 ∧
    printedMeasurementIdx 16 208 ∉ Finset.Icc (1 : ℤ) 16 := by
  decide

/-- Evaluating the literal strict-inequality bracket `strictLtInt` at the first row `p = 1` for
`E = 16` yields `0 ∉ {1, …, 16}`, whereas floor division yields `1 ∈ {1, …, 16}`. -/
theorem strictLtInt_at_first_row_zero :
    strictLtInt (((1 : ℚ) - 1) / (16 - 3)) + 1 = 0 ∧
    strictLtInt (((1 : ℚ) - 1) / (16 - 3)) + 1 ∉ Finset.Icc (1 : ℤ) 16 ∧
    ⌊(((1 : ℚ) - 1) / (16 - 3))⌋ + 1 = 1 ∧
    ⌊(((1 : ℚ) - 1) / (16 - 3))⌋ + 1 ∈ Finset.Icc (1 : ℤ) 16 := by
  refine ⟨by norm_num [strictLtInt], ?_, by norm_num, ?_⟩ <;> norm_num

end Papers.arxiv_2203_00250
