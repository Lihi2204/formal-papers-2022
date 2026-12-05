module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yee Ern Tan, "Counting rotational subsets
   of the circle $\mathbb{R}/\mathbb{Z}$ under the angle multiplying map $t\mapsto dt$",
   arXiv:2207.03594, https://arxiv.org/abs/2207.03594. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Circle.PeriodicExpansion

/-!
# Rotational Subsets, Orbits, and Modular-Inverse Definitions

Foundational definitions and API for rotational subsets of `UnitAddCircle` under the
angle-multiplying map `circleMulMap d`, from Section 1 (`Definition 1.1`) and Section 2 of
Yee Ern Tan, *Counting rotational subsets of the circle $\mathbb{R}/\mathbb{Z}$ under the
angle-multiplying map $t \mapsto dt$*, arXiv:2207.03594 (`main.tex`,
`\date{June 24, 2023}`).

## Main declarations

- `Papers.arxiv_2207_03594.circleSortedZMod`, `Papers.arxiv_2207_03594.circleMulOrbitSet`,
  `Papers.arxiv_2207_03594.circleMulOrbitFinset`: cyclic $\mathbb{Z}/|A|\mathbb{Z}$-indexing
  of finite circle subsets, forward orbits under `circleMulMap d`, and finite periodic orbit finsets
  matching `Function.minimalPeriod`.
- `Papers.arxiv_2207_03594.IsRotationalWith`, `Papers.arxiv_2207_03594.IsRotationalFor`,
  `Papers.arxiv_2207_03594.IsRotationalSet`, `Papers.arxiv_2207_03594.IsRotationalOrbitWith`,
  `Papers.arxiv_2207_03594.rotationNumber`: rotational sets and orbits with rotation number
  $p/q$, coprimality equivalence, $q$-periodicity, and $0$-exclusion.
- `Papers.arxiv_2207_03594.isRotationalWith_of_finVec`,
  `Papers.arxiv_2207_03594.coe_add_nat_div_eq`: enumeration constructor for rotational sets from
  monotone parameterizations on `Fin q`.
- `Papers.arxiv_2207_03594.zmodInvNat`: canonical representative of the inverse of $p$ in
  $\mathbb{Z}/q\mathbb{Z}$.

## Source correspondence

- `main.tex`:
  - Section 1 (Preliminaries, lines 38–39): `circleSortedZMod`, `circleMulOrbitSet`,
    `circleMulOrbitFinset`.
  - Section 1 Definition (lines 40–41): `IsRotationalWith`, `IsRotationalFor`, `IsRotationalSet`,
    `IsRotationalOrbitWith`, `rotationNumber`, `isRotationalOrbitWith_iff_coprime`.
  - Section 2 (line 87): `zmodInvNat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_03594

open Dynamics Function Set

/-! ### Sorted modular indexing and forward orbits -/

section SortedIndexingAndOrbits

/-- Cyclic sorted enumeration of a nonempty finite subset `A ⊆ UnitAddCircle` indexed by
`ZMod A.card` in increasing `[0, 1)` order. -/
noncomputable def circleSortedZMod (A : Finset UnitAddCircle) [NeZero A.card]
    (i : ZMod A.card) : UnitAddCircle :=
  circleFinsetSorted A ⟨i.val, ZMod.val_lt i⟩

/-- Definitional equality for `circleSortedZMod`. -/
lemma circleSortedZMod_def (A : Finset UnitAddCircle) [NeZero A.card] (i : ZMod A.card) :
    circleSortedZMod A i = circleFinsetSorted A ⟨i.val, ZMod.val_lt i⟩ := by rfl

/-- Every element indexed by `circleSortedZMod A` belongs to `A`. -/
@[simp] theorem circleSortedZMod_mem (A : Finset UnitAddCircle) [NeZero A.card]
    (i : ZMod A.card) : circleSortedZMod A i ∈ A :=
  circleFinsetSorted_mem A ⟨i.val, ZMod.val_lt i⟩

/-- `circleSortedZMod A` is injective on `ZMod A.card`. -/
theorem circleSortedZMod_injective (A : Finset UnitAddCircle) [NeZero A.card] :
    Function.Injective (circleSortedZMod A) := fun i j hij ↦ by
  rw [circleSortedZMod_def, circleSortedZMod_def] at hij
  exact ZMod.val_injective A.card (congrArg Fin.val (circleFinsetSorted_injective A hij))

/-- Equality of two `circleSortedZMod A` values is equivalent to equality of indices. -/
@[simp, grind =] theorem circleSortedZMod_inj (A : Finset UnitAddCircle) [NeZero A.card]
    {i j : ZMod A.card} : circleSortedZMod A i = circleSortedZMod A j ↔ i = j :=
  (circleSortedZMod_injective A).eq_iff

/-- Membership in `A` is equivalent to appearing in the range of `circleSortedZMod A`. -/
theorem mem_iff_exists_circleSortedZMod (A : Finset UnitAddCircle) [NeZero A.card]
    (x : UnitAddCircle) : x ∈ A ↔ ∃ i : ZMod A.card, circleSortedZMod A i = x := by
  rw [mem_iff_exists_circleFinsetSorted]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨(i.val : ZMod A.card), ?_⟩,
    fun ⟨i, hi⟩ ↦ ⟨⟨i.val, ZMod.val_lt i⟩, hi⟩⟩
  rw [circleSortedZMod_def]
  convert hi using 2
  exact Fin.ext (ZMod.val_natCast_of_lt i.isLt)

/-- The range of `circleSortedZMod A` equals `(A : Set UnitAddCircle)`. -/
theorem range_circleSortedZMod (A : Finset UnitAddCircle) [NeZero A.card] :
    Set.range (circleSortedZMod A) = (A : Set UnitAddCircle) :=
  Set.ext fun x ↦ (mem_iff_exists_circleSortedZMod A x).symm

/-- Strict order on `circleSortedZMod A` corresponds to comparison of canonical representatives
in `{0, …, A.card - 1}`. -/
theorem unitCircleLt_circleSortedZMod_iff (A : Finset UnitAddCircle)
    [NeZero A.card] (i j : ZMod A.card) :
    unitCircleLt (circleSortedZMod A i) (circleSortedZMod A j) ↔ i.val < j.val := by
  rw [circleSortedZMod_def, circleSortedZMod_def, unitCircleLt_iff]
  change (unitCircleRep ∘ circleFinsetSorted A) ⟨i.val, ZMod.val_lt i⟩ <
      (unitCircleRep ∘ circleFinsetSorted A) ⟨j.val, ZMod.val_lt j⟩ ↔ i.val < j.val
  rw [(unitCircleRep_circleFinsetSorted_strictMono A).lt_iff_lt]
  rfl

/-- Evaluating `circleSortedZMod A` at a natural number cast `< A.card` recovers
`circleFinsetSorted A`. -/
@[simp, grind =] theorem circleSortedZMod_natCast_of_lt (A : Finset UnitAddCircle) [NeZero A.card]
    {i : ℕ} (hi : i < A.card) :
    circleSortedZMod A (i : ZMod A.card) = circleFinsetSorted A ⟨i, hi⟩ := by
  rw [circleSortedZMod_def]
  congr 1
  exact Fin.ext (ZMod.val_natCast_of_lt hi)

/-- Evaluating `circleSortedZMod A` at `i.val` recovers `circleFinsetSorted A i`. -/
theorem circleSortedZMod_val (A : Finset UnitAddCircle) [NeZero A.card] (i : Fin A.card) :
    circleSortedZMod A (i.val : ZMod A.card) = circleFinsetSorted A i :=
  circleSortedZMod_natCast_of_lt A i.isLt

/-- Forward orbit `{(circleMulMap d)^[k] t | k ∈ ℕ}` of `t : UnitAddCircle`. -/
def circleMulOrbitSet (d : ℕ) (t : UnitAddCircle) : Set UnitAddCircle :=
  Set.range fun k : ℕ ↦ (circleMulMap d)^[k] t

/-- Definitional equality for `circleMulOrbitSet`. -/
lemma circleMulOrbitSet_def (d : ℕ) (t : UnitAddCircle) :
    circleMulOrbitSet d t = Set.range fun k : ℕ ↦ (circleMulMap d)^[k] t := by rfl

/-- Membership in `circleMulOrbitSet d t` is existence of a forward iterate. -/
@[simp, grind =] lemma mem_circleMulOrbitSet_iff {d : ℕ} {t x : UnitAddCircle} :
    x ∈ circleMulOrbitSet d t ↔ ∃ k : ℕ, (circleMulMap d)^[k] t = x := Iff.rfl

/-- Every point belongs to its own forward orbit under `circleMulMap d`. -/
theorem self_mem_circleMulOrbitSet (d : ℕ) (t : UnitAddCircle) :
    t ∈ circleMulOrbitSet d t :=
  ⟨0, rfl⟩

/-- `circleMulOrbitSet d t` is forward-invariant under `circleMulMap d`. -/
theorem circleMulMap_mem_circleMulOrbitSet {d : ℕ} {t x : UnitAddCircle}
    (hx : x ∈ circleMulOrbitSet d t) : circleMulMap d x ∈ circleMulOrbitSet d t := by
  obtain ⟨k, rfl⟩ := (mem_circleMulOrbitSet_iff).mp hx
  exact ⟨k + 1, Function.iterate_succ_apply' (circleMulMap d) k t⟩

/-- Every forward iterate `(circleMulMap d)^[k] t` belongs to `circleMulOrbitSet d t`. -/
theorem iterate_mem_circleMulOrbitSet (d : ℕ) (t : UnitAddCircle) (k : ℕ) :
    (circleMulMap d)^[k] t ∈ circleMulOrbitSet d t :=
  ⟨k, rfl⟩

/-- Forward orbits of points inside `circleMulOrbitSet d t` are contained in it. -/
theorem circleMulOrbitSet_subset_of_mem {d : ℕ} {t x : UnitAddCircle}
    (hx : x ∈ circleMulOrbitSet d t) : circleMulOrbitSet d x ⊆ circleMulOrbitSet d t := by
  intro y hy
  obtain ⟨m, rfl⟩ := (mem_circleMulOrbitSet_iff).mp hx
  obtain ⟨k, rfl⟩ := (mem_circleMulOrbitSet_iff).mp hy
  refine ⟨k + m, ?_⟩
  dsimp only
  rw [Function.iterate_add_apply]

/-- For a periodic point `(circleMulMap d)^[q] t = t` with `0 < q`, every point in the forward
orbit of `t` generates the same forward orbit. -/
theorem circleMulOrbitSet_eq_of_mem_of_iterate_eq {d q : ℕ} (hq : 0 < q) {t x : UnitAddCircle}
    (htq : (circleMulMap d)^[q] t = t) (hx : x ∈ circleMulOrbitSet d t) :
    circleMulOrbitSet d x = circleMulOrbitSet d t := by
  refine Set.Subset.antisymm (circleMulOrbitSet_subset_of_mem hx) ?_
  obtain ⟨m, rfl⟩ := (mem_circleMulOrbitSet_iff).mp hx
  have hmul : ∀ r : ℕ, (circleMulMap d)^[r * q] t = t := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, htq]
  have hm_le : m ≤ m * q := Nat.le_mul_of_pos_right m hq
  have ht_mem : t ∈ circleMulOrbitSet d ((circleMulMap d)^[m] t) := by
    refine ⟨m * q - m, ?_⟩
    dsimp only
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hm_le, hmul m]
  exact circleMulOrbitSet_subset_of_mem ht_mem

/-- Finite orbit `Finset` formed by the first `q` forward iterates of `t` under `circleMulMap d`. -/
noncomputable def circleMulOrbitFinset (d q : ℕ) (t : UnitAddCircle) :
    Finset UnitAddCircle :=
  (Finset.range q).image fun k ↦ (circleMulMap d)^[k] t

/-- Definitional equality for `circleMulOrbitFinset`. -/
lemma circleMulOrbitFinset_def (d q : ℕ) (t : UnitAddCircle) :
    circleMulOrbitFinset d q t = (Finset.range q).image fun k ↦ (circleMulMap d)^[k] t := by rfl

/-- Membership in `circleMulOrbitFinset d q t` is existence of an iterate with index `< q`. -/
@[simp, grind =] lemma mem_circleMulOrbitFinset_iff {d q : ℕ}
    {t x : UnitAddCircle} :
    x ∈ circleMulOrbitFinset d q t ↔ ∃ k < q, (circleMulMap d)^[k] t = x := by
  rw [circleMulOrbitFinset_def, Finset.mem_image]
  simp only [Finset.mem_range]

private lemma iterate_mod_eq_of_isPeriodicPt {α : Type*} (f : α → α) {t : α} {m : ℕ}
    (hm : f^[m] t = t) (k : ℕ) : f^[k] t = f^[k % m] t := by
  have hmul : ∀ r : ℕ, f^[r * m] t = t := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih => rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, hm]
  conv_lhs => rw [← Nat.div_add_mod k m, add_comm, mul_comm, Function.iterate_add_apply, hmul]

/-- When `(circleMulMap d)^[q] t = t` with `q ≠ 0`, `circleMulOrbitFinset d q t` has underlying
set equal to `circleMulOrbitSet d t`. -/
theorem coe_circleMulOrbitFinset_eq_circleMulOrbitSet {d q : ℕ} [NeZero q] {t : UnitAddCircle}
    (htq : (circleMulMap d)^[q] t = t) :
    (circleMulOrbitFinset d q t : Set UnitAddCircle) = circleMulOrbitSet d t := by
  ext x
  rw [Finset.mem_coe, mem_circleMulOrbitFinset_iff, mem_circleMulOrbitSet_iff]
  refine ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k % q, Nat.mod_lt k (NeZero.pos q), ?_⟩⟩
  rw [← iterate_mod_eq_of_isPeriodicPt (circleMulMap d) htq k, hk]

/-- When `(circleMulMap d)^[q] t = t` with `q ≠ 0`, `(circleMulOrbitFinset d q t).card` equals
the minimal period of `t` under `circleMulMap d`. -/
theorem card_circleMulOrbitFinset_eq_minimalPeriod {d q : ℕ} [NeZero q] {t : UnitAddCircle}
    (htq : (circleMulMap d)^[q] t = t) :
    (circleMulOrbitFinset d q t).card = Function.minimalPeriod (circleMulMap d) t := by
  set m := Function.minimalPeriod (circleMulMap d) t
  have hper : Function.IsPeriodicPt (circleMulMap d) q t := htq
  have hm_pos : 0 < m := hper.minimalPeriod_pos (NeZero.pos q)
  have hm_le : m ≤ q := hper.minimalPeriod_le (NeZero.pos q)
  have hm_per : (circleMulMap d)^[m] t = t := Function.iterate_minimalPeriod
  have hset_eq : circleMulOrbitFinset d q t =
      (Finset.range m).image fun k ↦ (circleMulMap d)^[k] t := by
    ext x
    rw [mem_circleMulOrbitFinset_iff, Finset.mem_image]
    refine ⟨fun ⟨k, _, hk⟩ ↦ ⟨k % m, Finset.mem_range.mpr (Nat.mod_lt k hm_pos), ?_⟩,
      fun ⟨k, hk, hkx⟩ ↦ ⟨k, (Finset.mem_range.mp hk).trans_le hm_le, hkx⟩⟩
    rw [← iterate_mod_eq_of_isPeriodicPt (circleMulMap d) hm_per k, hk]
  have hinj : Set.InjOn (fun k ↦ (circleMulMap d)^[k] t) (Finset.range m : Set ℕ) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    suffices hle : ∀ i j : ℕ, i < m → j < m → i ≤ j →
        (circleMulMap d)^[i] t = (circleMulMap d)^[j] t → i = j by
      rcases le_total a b with h | h
      · exact hle a b ha hb h hab
      · exact (hle b a hb ha h hab.symm).symm
    intro i j hi hj hij hij_eq
    by_contra hne
    have hlt : i < j := lt_of_le_of_ne hij hne
    have hr_pos : 0 < j - i := Nat.sub_pos_of_lt hlt
    have hr_lt : j - i < m := by omega
    have hr_per : (circleMulMap d)^[j - i] t = t := by
      have h1 : (circleMulMap d)^[m - i] ((circleMulMap d)^[i] t) = t := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi.le, hm_per]
      have h2 : (circleMulMap d)^[m - i] ((circleMulMap d)^[j] t) = (circleMulMap d)^[j - i] t := by
        rw [← Function.iterate_add_apply, show m - i + j = (j - i) + m by omega,
          Function.iterate_add_apply, hm_per]
      rw [← h2, ← hij_eq, h1]
    exact Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod hr_pos.ne' hr_lt hr_per
  rw [hset_eq, Finset.card_image_of_injOn hinj, Finset.card_range]

/-- Any finset coinciding with the forward orbit of a `q`-periodic point (`q ≠ 0`) has
cardinality equal to `Function.minimalPeriod (circleMulMap d) t`. -/
theorem card_eq_minimalPeriod_of_coe_eq_circleMulOrbitSet {d q : ℕ} [NeZero q]
    {O : Finset UnitAddCircle} {t : UnitAddCircle} (htq : (circleMulMap d)^[q] t = t)
    (hO : (O : Set UnitAddCircle) = circleMulOrbitSet d t) :
    O.card = Function.minimalPeriod (circleMulMap d) t := by
  have hfin : O = circleMulOrbitFinset d q t :=
    Finset.coe_injective (hO.trans (coe_circleMulOrbitFinset_eq_circleMulOrbitSet htq).symm)
  rw [hfin, card_circleMulOrbitFinset_eq_minimalPeriod htq]

end SortedIndexingAndOrbits

/-! ### Rotational sets, rotational orbits, and rotation number -/

section RotationalDefinitions

/-- A finite subset `A ⊆ UnitAddCircle` is `σ_d`-rotational with parameters `(p, q)` when
`2 ≤ d`, `1 ≤ p < q`, `A.card = q`, and `circleMulMap d` shifts the sorted enumeration of `A`
cyclically by `+p (mod q)`. -/
def IsRotationalWith (d p q : ℕ) (A : Finset UnitAddCircle) : Prop :=
  2 ≤ d ∧ 1 ≤ p ∧ p < q ∧ A.card = q ∧
    ∀ i : Fin A.card,
      circleMulMap d (circleFinsetSorted A i) =
        circleFinsetSorted A ⟨(i.val + p) % A.card, Nat.mod_lt _ i.pos⟩

/-- Definitional equality for `IsRotationalWith`. -/
lemma isRotationalWith_def (d p q : ℕ) (A : Finset UnitAddCircle) :
    IsRotationalWith d p q A =
      (2 ≤ d ∧ 1 ≤ p ∧ p < q ∧ A.card = q ∧
        ∀ i : Fin A.card,
          circleMulMap d (circleFinsetSorted A i) =
            circleFinsetSorted A ⟨(i.val + p) % A.card, Nat.mod_lt _ i.pos⟩) := by rfl

/-- Characterization of `IsRotationalWith` via parameters and sorted cyclic shift. -/
@[simp, grind =] lemma isRotationalWith_iff {d p q : ℕ} {A : Finset UnitAddCircle} :
    IsRotationalWith d p q A ↔
      2 ≤ d ∧ 1 ≤ p ∧ p < q ∧ A.card = q ∧
        ∀ i : Fin A.card,
          circleMulMap d (circleFinsetSorted A i) =
            circleFinsetSorted A ⟨(i.val + p) % A.card, Nat.mod_lt _ i.pos⟩ := Iff.rfl

/-- Parameter bound `2 ≤ d` from `IsRotationalWith`. -/
theorem IsRotationalWith.two_le_d {d p q : ℕ} {A : Finset UnitAddCircle}
    (h : IsRotationalWith d p q A) : 2 ≤ d := ((isRotationalWith_iff).mp h).1

/-- Parameter bound `1 ≤ p` from `IsRotationalWith`. -/
theorem IsRotationalWith.one_le_p {d p q : ℕ} {A : Finset UnitAddCircle}
    (h : IsRotationalWith d p q A) : 1 ≤ p := ((isRotationalWith_iff).mp h).2.1

/-- Parameter bound `p < q` from `IsRotationalWith`. -/
theorem IsRotationalWith.p_lt_q {d p q : ℕ} {A : Finset UnitAddCircle}
    (h : IsRotationalWith d p q A) : p < q := ((isRotationalWith_iff).mp h).2.2.1

/-- Parameter bound `2 ≤ q` from `IsRotationalWith`. -/
theorem IsRotationalWith.two_le_q {d p q : ℕ} {A : Finset UnitAddCircle}
    (h : IsRotationalWith d p q A) : 2 ≤ q := by
  have hp := h.one_le_p
  have hpq := h.p_lt_q
  omega

/-- Cardinality `A.card = q` from `IsRotationalWith`. -/
theorem IsRotationalWith.card_eq {d p q : ℕ} {A : Finset UnitAddCircle}
    (h : IsRotationalWith d p q A) : A.card = q := ((isRotationalWith_iff).mp h).2.2.2.1

/-- `NeZero q` instance extracted from `IsRotationalWith`. -/
theorem IsRotationalWith.neZero_q {d p q : ℕ} {A : Finset UnitAddCircle}
    (h : IsRotationalWith d p q A) : NeZero q :=
  ⟨by have hq := h.two_le_q; omega⟩

/-- `NeZero A.card` instance extracted from `IsRotationalWith`. -/
theorem IsRotationalWith.neZero_card {d p q : ℕ} {A : Finset UnitAddCircle}
    (h : IsRotationalWith d p q A) : NeZero A.card :=
  ⟨by have hq := h.two_le_q; have hcard := h.card_eq; omega⟩

/-- Action of `circleMulMap d` on `circleFinsetSorted A i` from `IsRotationalWith`. -/
theorem IsRotationalWith.circleMulMap_circleFinsetSorted {d p q : ℕ} {A : Finset UnitAddCircle}
    (h : IsRotationalWith d p q A) (i : Fin A.card) :
    circleMulMap d (circleFinsetSorted A i) =
      circleFinsetSorted A ⟨(i.val + p) % A.card, Nat.mod_lt _ i.pos⟩ :=
  ((isRotationalWith_iff).mp h).2.2.2.2 i

/-- Characterization of `IsRotationalWith` using modular indexing `circleSortedZMod`. -/
theorem isRotationalWith_iff_circleSortedZMod {d p q : ℕ} {A : Finset UnitAddCircle}
    [NeZero A.card] :
    IsRotationalWith d p q A ↔
      2 ≤ d ∧ 1 ≤ p ∧ p < q ∧ A.card = q ∧
        ∀ i : ZMod A.card,
          circleMulMap d (circleSortedZMod A i) = circleSortedZMod A (i + (p : ZMod A.card)) := by
  rw [isRotationalWith_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hi := h ⟨i.val, ZMod.val_lt i⟩
    rw [circleSortedZMod_def, hi, circleSortedZMod_def]
    congr 1
    refine Fin.ext ?_
    change (i.val + p) % A.card = (i + (p : ZMod A.card)).val
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  · have hi := h (i.val : ZMod A.card)
    rw [circleSortedZMod_natCast_of_lt A i.isLt, circleSortedZMod_def] at hi
    rw [hi]
    congr 1
    refine Fin.ext ?_
    change ((i.val : ZMod A.card) + (p : ZMod A.card)).val = (i.val + p) % A.card
    rw [ZMod.val_add, ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast, Nat.add_mod_mod]

/-- Action of `circleMulMap d` on `circleSortedZMod A i` from `IsRotationalWith`. -/
theorem IsRotationalWith.circleMulMap_circleSortedZMod {d p q : ℕ} {A : Finset UnitAddCircle}
    (h : IsRotationalWith d p q A) [NeZero A.card] (i : ZMod A.card) :
    circleMulMap d (circleSortedZMod A i) = circleSortedZMod A (i + (p : ZMod A.card)) :=
  ((isRotationalWith_iff_circleSortedZMod).mp h).2.2.2.2 i

/-- Iterated action of `circleMulMap d` on `circleSortedZMod A i` from `IsRotationalWith`. -/
theorem IsRotationalWith.iterate_circleSortedZMod {d p q : ℕ} {A : Finset UnitAddCircle}
    (h : IsRotationalWith d p q A) [NeZero A.card] (i : ZMod A.card) (k : ℕ) :
    (circleMulMap d)^[k] (circleSortedZMod A i) =
      circleSortedZMod A (i + (k : ZMod A.card) * (p : ZMod A.card)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, h.circleMulMap_circleSortedZMod]
    congr 1
    push_cast
    ring

/-- Any `σ_d`-rotational set is forward-invariant under `circleMulMap d`. -/
theorem IsRotationalWith.circleMulMap_mem {d p q : ℕ} {A : Finset UnitAddCircle}
    (h : IsRotationalWith d p q A) {x : UnitAddCircle} (hx : x ∈ A) : circleMulMap d x ∈ A := by
  obtain ⟨i, rfl⟩ := (mem_iff_exists_circleFinsetSorted A x).mp hx
  rw [h.circleMulMap_circleFinsetSorted i]
  exact circleFinsetSorted_mem A _

/-- Every forward iterate of a point in a `σ_d`-rotational set remains in the set. -/
theorem IsRotationalWith.iterate_mem {d p q : ℕ} {A : Finset UnitAddCircle}
    (h : IsRotationalWith d p q A) {x : UnitAddCircle} (hx : x ∈ A) (k : ℕ) :
    (circleMulMap d)^[k] x ∈ A := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact h.circleMulMap_mem ih

/-- Every element of a `σ_d`-rotational set of size `q` is `q`-periodic under `circleMulMap d`. -/
theorem IsRotationalWith.iterate_q_eq_self {d p q : ℕ} {A : Finset UnitAddCircle}
    (h : IsRotationalWith d p q A) {x : UnitAddCircle} (hx : x ∈ A) :
    (circleMulMap d)^[q] x = x := by
  have hne : NeZero A.card := h.neZero_card
  obtain ⟨i, rfl⟩ := (mem_iff_exists_circleSortedZMod A x).mp hx
  rw [h.iterate_circleSortedZMod i q, ← h.card_eq, ZMod.natCast_self, zero_mul, add_zero]

/-- `0 : UnitAddCircle` never belongs to a rotational set. -/
theorem IsRotationalWith.zero_notMem {d p q : ℕ} {A : Finset UnitAddCircle}
    (h : IsRotationalWith d p q A) : (0 : UnitAddCircle) ∉ A := by
  intro h0
  obtain ⟨i, hi⟩ := (mem_iff_exists_circleFinsetSorted A 0).mp h0
  have hpos : 0 < A.card := by have hq := h.two_le_q; rw [h.card_eq]; omega
  have hi0 : i = ⟨0, hpos⟩ := by
    by_contra hne
    have hlt : (⟨0, hpos⟩ : Fin A.card) < i :=
      Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero fun hz ↦ hne (Fin.ext hz))
    have hrep : unitCircleRep (circleFinsetSorted A ⟨0, hpos⟩) <
        unitCircleRep (circleFinsetSorted A i) :=
      unitCircleRep_circleFinsetSorted_strictMono A hlt
    rw [hi, unitCircleRep_zero] at hrep
    exact absurd hrep (not_lt.mpr (unitCircleRep_nonneg _))
  subst hi0
  have hmap := h.circleMulMap_circleFinsetSorted ⟨0, hpos⟩
  rw [hi, circleMulMap_zero, ← hi] at hmap
  have hidx := congrArg Fin.val (circleFinsetSorted_injective A hmap)
  simp only [zero_add] at hidx
  have hp_lt : p < A.card := h.card_eq ▸ h.p_lt_q
  rw [Nat.mod_eq_of_lt hp_lt] at hidx
  have hp1 := h.one_le_p
  omega

/-- For every `x ∈ A` in a rotational set, `circleMulMap d x ≠ 0`. -/
theorem IsRotationalWith.circleMulMap_ne_zero {d p q : ℕ} {A : Finset UnitAddCircle}
    (h : IsRotationalWith d p q A) {x : UnitAddCircle} (hx : x ∈ A) :
    circleMulMap d x ≠ 0 :=
  fun hz ↦ h.zero_notMem (hz ▸ h.circleMulMap_mem hx)

/-- Construct `IsRotationalWith d p q A` from a strictly `[0, 1)`-increasing enumeration
`f : Fin q → UnitAddCircle` whose range is `A` and on which `circleMulMap d` acts by `+p mod q`. -/
theorem isRotationalWith_of_finVec {d p q : ℕ} (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq : p < q)
    {A : Finset UnitAddCircle} (f : Fin q → UnitAddCircle)
    (hf_mono : StrictMono (unitCircleRep ∘ f))
    (hf_range : Set.range f = (A : Set UnitAddCircle))
    (hf_map : ∀ i : Fin q,
      circleMulMap d (f i) = f ⟨(i.val + p) % q, Nat.mod_lt _ (by omega)⟩) :
    IsRotationalWith d p q A := by
  obtain ⟨hk, hExt⟩ := circleFinsetSorted_ext hf_mono hf_range
  refine (isRotationalWith_iff).mpr ⟨hd, hp, hpq, hk.symm, fun i ↦ ?_⟩
  let i' : Fin q := ⟨i.val, hk.symm ▸ i.isLt⟩
  have h1 : circleFinsetSorted A i = f i' := (hExt i').symm
  have hidx_eq : ((i'.val + p) % q) = (i.val + p) % A.card := by simp [i', hk]
  have h2 : circleFinsetSorted A ⟨(i.val + p) % A.card, Nat.mod_lt _ i.pos⟩ =
      f ⟨(i'.val + p) % q, Nat.mod_lt _ (by omega)⟩ := by
    have hExt' := hExt ⟨(i'.val + p) % q, Nat.mod_lt _ (by omega)⟩
    rw [hExt']
    congr 1
    exact Fin.ext hidx_eq.symm
  rw [h1, hf_map i', ← h2]

/-- Modular reduction in `UnitAddCircle` for a rational numerator `a = n * (a / n) + k`. -/
theorem coe_add_nat_div_eq {a k n : ℕ} (hk : a = n * (a / n) + k) (hn : n ≠ 0) :
    (((a : ℝ) / (n : ℝ)) : UnitAddCircle) = (((k : ℝ) / (n : ℝ)) : UnitAddCircle) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hreal : (a : ℝ) / (n : ℝ) = (k : ℝ) / (n : ℝ) + (((a / n : ℕ) : ℤ) : ℝ) := by
    have hk_real : (a : ℝ) = (n : ℝ) * ((a / n : ℕ) : ℝ) + (k : ℝ) := by exact_mod_cast hk
    rw [Int.cast_natCast, hk_real]
    field_simp [hn_ne]
    ring
  rw [hreal, UnitAddCircle.coe_add_int]

/-- `A` is `σ_d`-rotational if it satisfies `IsRotationalWith d p q A` for some `p, q`. -/
def IsRotationalFor (d : ℕ) (A : Finset UnitAddCircle) : Prop :=
  ∃ p q : ℕ, IsRotationalWith d p q A

/-- Definitional equality for `IsRotationalFor`. -/
lemma isRotationalFor_def (d : ℕ) (A : Finset UnitAddCircle) :
    IsRotationalFor d A = ∃ p q : ℕ, IsRotationalWith d p q A := by rfl

/-- Characterization of `IsRotationalFor`. -/
@[simp, grind =] lemma isRotationalFor_iff {d : ℕ} {A : Finset UnitAddCircle} :
    IsRotationalFor d A ↔ ∃ p q : ℕ, IsRotationalWith d p q A := Iff.rfl

/-- `A` is rotational if it is `σ_d`-rotational for some `d ≥ 2`. -/
def IsRotationalSet (A : Finset UnitAddCircle) : Prop :=
  ∃ d p q : ℕ, IsRotationalWith d p q A

/-- Definitional equality for `IsRotationalSet`. -/
lemma isRotationalSet_def (A : Finset UnitAddCircle) :
    IsRotationalSet A = ∃ d p q : ℕ, IsRotationalWith d p q A := by rfl

/-- Characterization of `IsRotationalSet`. -/
@[simp, grind =] lemma isRotationalSet_iff {A : Finset UnitAddCircle} :
    IsRotationalSet A ↔ ∃ d p q : ℕ, IsRotationalWith d p q A := Iff.rfl

/-- `A` is a `σ_d`-rotational orbit with parameters `(p, q)` if `IsRotationalWith d p q A`
and `A` is the forward orbit of some `t ∈ A` under `circleMulMap d`. -/
def IsRotationalOrbitWith (d p q : ℕ) (A : Finset UnitAddCircle) : Prop :=
  IsRotationalWith d p q A ∧ ∃ t ∈ A, (A : Set UnitAddCircle) = circleMulOrbitSet d t

/-- Definitional equality for `IsRotationalOrbitWith`. -/
lemma isRotationalOrbitWith_def (d p q : ℕ) (A : Finset UnitAddCircle) :
    IsRotationalOrbitWith d p q A =
      (IsRotationalWith d p q A ∧ ∃ t ∈ A, (A : Set UnitAddCircle) = circleMulOrbitSet d t) := by
  rfl

/-- Characterization of `IsRotationalOrbitWith`. -/
@[simp, grind =] lemma isRotationalOrbitWith_iff {d p q : ℕ} {A : Finset UnitAddCircle} :
    IsRotationalOrbitWith d p q A ↔
      IsRotationalWith d p q A ∧ ∃ t ∈ A, (A : Set UnitAddCircle) = circleMulOrbitSet d t :=
  Iff.rfl

private lemma coprime_of_mul_zmod_eq_one {p q k : ℕ} (hq : 2 ≤ q)
    (hk : (k : ZMod q) * (p : ZMod q) = 1) : Nat.Coprime p q := by
  have hmod : (k * p) % q = 1 := by
    have hcast : ((k * p : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
      push_cast
      exact hk
    have heq := (ZMod.natCast_eq_natCast_iff (k * p) 1 q).mp hcast
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < q)] at heq
  exact Nat.coprime_iff_gcd_eq_one.mpr (by
    have hd1 : Nat.gcd p q ∣ q := Nat.gcd_dvd_right p q
    have hd2 : Nat.gcd p q ∣ k * p := dvd_mul_of_dvd_right (Nat.gcd_dvd_left p q) k
    have hdiv : Nat.gcd p q ∣ 1 := by
      have hsub := Nat.mod_add_div (k * p) q
      rw [hmod] at hsub
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_left hd1 _)).mp (hsub.symm ▸ hd2)
    exact Nat.dvd_one.mp hdiv)

/-- A `σ_d`-rotational set with parameters `(p, q)` is a single orbit if and only if
`Nat.Coprime p q`. -/
theorem isRotationalOrbitWith_iff_coprime {d p q : ℕ} {A : Finset UnitAddCircle} :
    IsRotationalOrbitWith d p q A ↔ IsRotationalWith d p q A ∧ Nat.Coprime p q := by
  rw [isRotationalOrbitWith_iff]
  refine ⟨fun ⟨hA, t, ht, hOrb⟩ ↦ ⟨hA, ?_⟩, fun ⟨hA, hpq⟩ ↦ ⟨hA, ?_⟩⟩
  · have hne : NeZero A.card := hA.neZero_card
    obtain ⟨i₀, rfl⟩ := (mem_iff_exists_circleSortedZMod A t).mp ht
    have hmem : circleSortedZMod A (i₀ + 1) ∈ circleMulOrbitSet d (circleSortedZMod A i₀) := by
      rw [← hOrb, Finset.mem_coe]
      exact circleSortedZMod_mem A (i₀ + 1)
    obtain ⟨k, hk⟩ := (mem_circleMulOrbitSet_iff).mp hmem
    rw [hA.iterate_circleSortedZMod i₀ k, circleSortedZMod_inj, add_left_cancel_iff] at hk
    have hk_q : (k : ZMod q) * (p : ZMod q) = 1 := by
      rw [← hA.card_eq]
      exact hk
    exact coprime_of_mul_zmod_eq_one hA.two_le_q hk_q
  · have hne : NeZero A.card := hA.neZero_card
    have hne_q : NeZero q := hA.neZero_q
    refine ⟨circleSortedZMod A 0, circleSortedZMod_mem A 0, Set.Subset.antisymm ?_ ?_⟩
    · intro x hx
      rw [Finset.mem_coe] at hx
      obtain ⟨i, rfl⟩ := (mem_iff_exists_circleSortedZMod A x).mp hx
      have hp_inv : ((p : ZMod q)⁻¹) * (p : ZMod q) = 1 := by
        rw [mul_comm]
        exact ZMod.coe_mul_inv_eq_one p hpq
      have hp_inv_card : ((p : ZMod A.card)⁻¹) * (p : ZMod A.card) = 1 := by
        rw [hA.card_eq]
        exact hp_inv
      let u : ZMod A.card := i * (p : ZMod A.card)⁻¹
      refine (mem_circleMulOrbitSet_iff).mpr ⟨u.val, ?_⟩
      rw [hA.iterate_circleSortedZMod 0 u.val, zero_add, ZMod.natCast_zmod_val,
        show u * (p : ZMod A.card) = i * ((p : ZMod A.card)⁻¹ * (p : ZMod A.card)) by
          dsimp only [u]; ring,
        hp_inv_card, mul_one]
    · intro x hx
      obtain ⟨k, rfl⟩ := (mem_circleMulOrbitSet_iff).mp hx
      rw [Finset.mem_coe]
      exact hA.iterate_mem (circleSortedZMod_mem A 0) k

/-- Geometric rotation number $p / q \in \mathbb{Q}$ attached to parameters `(p, q)`. -/
def rotationNumber (p q : ℕ) : ℚ := (p : ℚ) / (q : ℚ)

/-- Definitional equality for `rotationNumber`. -/
lemma rotationNumber_def (p q : ℕ) : rotationNumber p q = (p : ℚ) / (q : ℚ) := by rfl

/-- Evaluation of `rotationNumber`. -/
@[simp, grind =] lemma rotationNumber_apply (p q : ℕ) :
    rotationNumber p q = (p : ℚ) / (q : ℚ) := by rfl

/-- Dividing numerator and denominator by `p.gcd q` preserves `rotationNumber` whenever `0 < q`. -/
theorem rotationNumber_div_gcd (p q : ℕ) (hq : 0 < q) :
    rotationNumber (p / p.gcd q) (q / p.gcd q) = rotationNumber p q := by
  set n := p.gcd q
  have hn_pos : 0 < n := Nat.gcd_pos_of_pos_right p hq
  have hdn_q : n ∣ q := Nat.gcd_dvd_right p q
  have hdn_p : n ∣ p := Nat.gcd_dvd_left p q
  have hqn_pos : 0 < q / n := Nat.div_pos (Nat.le_of_dvd hq hdn_q) hn_pos
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hqn_ne : ((q / n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hqn_pos.ne'
  rw [rotationNumber_apply, rotationNumber_apply, div_eq_div_iff hqn_ne hq_ne]
  norm_cast
  calc (p / n) * q
      = (p / n) * (n * (q / n)) := by rw [Nat.mul_div_cancel' hdn_q]
    _ = ((p / n) * n) * (q / n) := by ring
    _ = p * (q / n) := by rw [Nat.div_mul_cancel hdn_p]

/-- Canonical representative in `{0, …, q - 1}` of the multiplicative inverse of `p` in
`ZMod q`. -/
def zmodInvNat (p q : ℕ) : ℕ := ((p : ZMod q)⁻¹).val

/-- Definitional equality for `zmodInvNat`. -/
lemma zmodInvNat_def (p q : ℕ) : zmodInvNat p q = ((p : ZMod q)⁻¹).val := by rfl

/-- Whenever `0 < q`, `zmodInvNat p q < q`. -/
theorem zmodInvNat_lt {p q : ℕ} (hq : 0 < q) : zmodInvNat p q < q := by
  have hne : NeZero q := ⟨hq.ne'⟩
  rw [zmodInvNat_def]
  exact ZMod.val_lt _

/-- When `Nat.Coprime p q` and `q ≠ 0`, `(p : ZMod q) * (zmodInvNat p q : ZMod q) = 1`. -/
theorem natCast_mul_zmodInvNat {p q : ℕ} (hpq : Nat.Coprime p q) [NeZero q] :
    (p : ZMod q) * (zmodInvNat p q : ZMod q) = 1 := by
  rw [zmodInvNat_def, ZMod.natCast_zmod_val]
  exact ZMod.coe_mul_inv_eq_one p hpq

/-- When `Nat.Coprime p q` and `2 ≤ q`, `(p * zmodInvNat p q) % q = 1`. -/
theorem mul_zmodInvNat_mod_eq_one {p q : ℕ} (hpq : Nat.Coprime p q) (hq : 2 ≤ q) :
    (p * zmodInvNat p q) % q = 1 := by
  have hne : NeZero q := ⟨by omega⟩
  have hcast : ((p * zmodInvNat p q : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
    push_cast
    exact natCast_mul_zmodInvNat hpq
  have hmod := (ZMod.natCast_eq_natCast_iff (p * zmodInvNat p q) 1 q).mp hcast
  rwa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < q)] at hmod

/-- When `Nat.Coprime p q` and `2 ≤ q`, `0 < zmodInvNat p q`. -/
theorem zmodInvNat_pos {p q : ℕ} (hpq : Nat.Coprime p q) (hq : 2 ≤ q) :
    0 < zmodInvNat p q := by
  by_contra h0
  have hz : zmodInvNat p q = 0 := by omega
  have h1 := mul_zmodInvNat_mod_eq_one hpq hq
  rw [hz, mul_zero, Nat.zero_mod] at h1
  exact absurd h1 (by decide)

end RotationalDefinitions

end Papers.arxiv_2207_03594
