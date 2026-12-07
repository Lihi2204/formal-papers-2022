module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Bera, "A matrix for counting paths in
   acyclic colored digraphs", arXiv:2204.03367 (v2), https://arxiv.org/abs/2204.03367, DOI:
   https://doi.org/10.1007/s00373-024-02785-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03367.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

import Mathlib.Tactic

/-!
# Linear Subdigraphs, Graphical Determinants, and Standard Cycle Representation

This module establishes basic properties of linear subdigraphs, the graphical determinant
expansion, the standard representation of directed cycles, and peak-prefix extraction for
non-increasing vertex lists in Sudip Bera, *A matrix for counting paths in acyclic colored
digraphs* (`arXiv:2204.03367`, Section 2).

## Main declarations

* **Graphical determinant**: `LinearSubdigraph.permWeight_def`, `LinearSubdigraph.permWeight_one`,
  `LinearSubdigraph.permWeight_mul_swap`, `LinearSubdigraph.permWeight_mul_swap_eq`,
  `LinearSubdigraph.det_eq_sum_permWeight_orbitCount`,
  `LinearSubdigraph.det_eq_sum_permWeight_add_orbitCount`.
* **Cycle finsets & standard representation**: `LinearSubdigraph.sameCycleFinset_nonempty`,
  `LinearSubdigraph.sameCycleFinset_congr`, `LinearSubdigraph.card_sameCycleFinset_pos`,
  `LinearSubdigraph.one_lt_card_sameCycleFinset_iff`,
  `LinearSubdigraph.sameCycle_iff_exists_fin_pow`, `LinearSubdigraph.sameCycle_cycleMin`,
  `LinearSubdigraph.cycleMin_le`, `LinearSubdigraph.le_cycleMin_iff`,
  `LinearSubdigraph.cycleMin_congr`, `LinearSubdigraph.cycleMin_eq_iff`,
  `LinearSubdigraph.cycleMin_lt_of_ne`, `LinearSubdigraph.lt_apply_of_cycleMin_eq`,
  `LinearSubdigraph.lt_inv_apply_of_cycleMin_eq`, `LinearSubdigraph.sameCycle_cycleMax`,
  `LinearSubdigraph.le_cycleMax`, `LinearSubdigraph.cycleMax_congr`,
  `LinearSubdigraph.cycleMax_eq_iff`, `LinearSubdigraph.cycleMin_le_cycleMax`,
  `LinearSubdigraph.cycleMin_lt_cycleMax_iff`, `LinearSubdigraph.permCycleVertices_def`,
  `LinearSubdigraph.permCycleStd_def`, `LinearSubdigraph.permCycleVertices_congr`,
  `LinearSubdigraph.permCycleStd_congr`, `LinearSubdigraph.length_permCycleVertices`,
  `LinearSubdigraph.length_permCycleStd`, `LinearSubdigraph.permCycleVertices_nodup`,
  `LinearSubdigraph.mem_permCycleVertices_iff`, `LinearSubdigraph.mem_permCycleStd_iff`,
  `LinearSubdigraph.getElem_permCycleStd_eq_pow`, `LinearSubdigraph.isChain_permCycleStd`,
  `LinearSubdigraph.permCycleStd_head?`, `LinearSubdigraph.permCycleStd_getLast?`.
* **Increasing and decreasing paths**: `LinearSubdigraph.isIncreasingPath_def`,
  `LinearSubdigraph.isDecreasingPath_def`,
  `LinearSubdigraph.exists_peak_prefix_of_nodup_not_isChain`.
-/

namespace Papers.arxiv_2204_03367

namespace LinearSubdigraph

public section

/-! ### Graphical determinant -/

section GraphicalDet

variable {V R : Type*}

/-- Defining equation for `permWeight`. -/
theorem permWeight_def [Fintype V] [CommMonoid R] (A : Matrix V V R) (σ : Equiv.Perm V) :
    permWeight A σ = ∏ v : V, A v (σ v) :=
  rfl

/-- The identity linear subdigraph has weight equal to the product of the diagonal entries of
`A`. -/
@[simp]
theorem permWeight_one [Fintype V] [CommMonoid R] (A : Matrix V V R) :
    permWeight A 1 = ∏ v : V, A v v :=
  rfl

/-- Splitting the weight of `σ * Equiv.swap a b` at two distinct vertices `a ≠ b`: the edges out
of `a` and `b` are swapped while all other edges are unchanged. -/
theorem permWeight_mul_swap [Fintype V] [DecidableEq V] [CommMonoid R]
    (A : Matrix V V R) (σ : Equiv.Perm V) {a b : V} (hab : a ≠ b) :
    permWeight A (σ * Equiv.swap a b) =
      A a (σ b) * A b (σ a) * ∏ v ∈ Finset.univ \ {a, b}, A v (σ v) := by
  rw [permWeight_def]
  have ha : a ∈ (Finset.univ : Finset V) := Finset.mem_univ a
  rw [← Finset.mul_prod_erase Finset.univ (fun v ↦ A v ((σ * Equiv.swap a b) v)) ha]
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase a)
    (fun v ↦ A v ((σ * Equiv.swap a b) v)) hb]
  have hrest : ∏ v ∈ (Finset.univ.erase a).erase b, A v ((σ * Equiv.swap a b) v) =
      ∏ v ∈ Finset.univ \ {a, b}, A v (σ v) := by
    refine Finset.prod_bij (fun v _ ↦ v) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hv
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or]
      exact ⟨hv.2, hv.1⟩
    · intro _ _ _ _ h
      exact h
    · intro v hv
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hv
      exact ⟨v, Finset.mem_erase.mpr ⟨hv.2, Finset.mem_erase.mpr ⟨hv.1, Finset.mem_univ v⟩⟩, rfl⟩
    · intro v hv
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hv
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hv.2 hv.1]
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
    hrest, mul_assoc]

/-- Right-multiplying `σ` by `Equiv.swap a b` preserves `permWeight` whenever the swapped out-edges
from `a` and `b` carry the same matrix entries as the original ones. -/
theorem permWeight_mul_swap_eq [Fintype V] [DecidableEq V] [CommMonoid R]
    {A : Matrix V V R} {σ : Equiv.Perm V} {a b : V}
    (ha : A a (σ b) = A a (σ a)) (hb : A b (σ a) = A b (σ b)) :
    permWeight A (σ * Equiv.swap a b) = permWeight A σ := by
  by_cases hab : a = b
  · subst hab
    rw [Equiv.swap_self]
    rfl
  · have h1 := permWeight_mul_swap A σ hab
    have h2 := permWeight_mul_swap A (σ * Equiv.swap a b) hab
    have hinv : σ * Equiv.swap a b * Equiv.swap a b = σ := by
      simp [mul_assoc]
    have hrest : ∏ v ∈ Finset.univ \ {a, b}, A v ((σ * Equiv.swap a b) v) =
        ∏ v ∈ Finset.univ \ {a, b}, A v (σ v) := by
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hv
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hv.1 hv.2]
    rw [hinv, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.Perm.mul_apply,
      Equiv.swap_apply_left, hrest] at h2
    rw [h1, ha, hb, ← h2]

/-- Graphical determinant formula: `A.det` is the signed sum over all permutations `σ` of
`(-1) ^ (Fintype.card V - TauCeti.orbitCount σ) * permWeight A σ`. -/
theorem det_eq_sum_permWeight_orbitCount [Fintype V] [DecidableEq V] [CommRing R]
    (A : Matrix V V R) :
    A.det = ∑ σ : Equiv.Perm V,
      (-1 : R) ^ (Fintype.card V - TauCeti.orbitCount σ) * permWeight A σ := by
  rw [Matrix.det_apply, ← Equiv.sum_comp (Equiv.inv (Equiv.Perm V))]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hprod : ∏ i : V, A (σ⁻¹ i) i = permWeight A σ := by
    rw [permWeight_def, ← Equiv.prod_comp σ]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, hprod]
  rw [Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount σ, Units.smul_def, zsmul_eq_mul]
  push_cast
  rfl

/-- Additive graphical determinant formula: `A.det` is the signed sum over all permutations `σ`
of `(-1) ^ (Fintype.card V + TauCeti.orbitCount σ) * permWeight A σ`. -/
theorem det_eq_sum_permWeight_add_orbitCount [Fintype V] [DecidableEq V] [CommRing R]
    (A : Matrix V V R) :
    A.det = ∑ σ : Equiv.Perm V,
      (-1 : R) ^ (Fintype.card V + TauCeti.orbitCount σ) * permWeight A σ := by
  rw [det_eq_sum_permWeight_orbitCount]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hle : TauCeti.orbitCount σ ≤ Fintype.card V :=
    Nat.card_eq_fintype_card (α := V) ▸ σ.orbitCount_le_card
  have heq : Fintype.card V + TauCeti.orbitCount σ =
      (Fintype.card V - TauCeti.orbitCount σ) + 2 * TauCeti.orbitCount σ := by omega
  rw [heq, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

end GraphicalDet

/-! ### Standard representation of cycles -/

section CycleFinset

variable {V : Type*} [Fintype V]

/-- Every vertex belongs to its own cycle finset, so `sameCycleFinset σ v` is nonempty. -/
theorem sameCycleFinset_nonempty (σ : Equiv.Perm V) (v : V) :
    (sameCycleFinset σ v).Nonempty :=
  ⟨v, mem_sameCycleFinset.mpr (Equiv.Perm.SameCycle.refl σ v)⟩

/-- Vertices in the same cycle of `σ` determine the same cycle finset. -/
theorem sameCycleFinset_congr {σ : Equiv.Perm V} {u v : V} (h : σ.SameCycle u v) :
    sameCycleFinset σ u = sameCycleFinset σ v := by
  ext w
  simp only [mem_sameCycleFinset]
  exact ⟨fun huw ↦ h.symm.trans huw, fun hvw ↦ h.trans hvw⟩

/-- The cardinality of a cycle finset is strictly positive. -/
theorem card_sameCycleFinset_pos (σ : Equiv.Perm V) (v : V) :
    0 < (sameCycleFinset σ v).card :=
  (sameCycleFinset_nonempty σ v).card_pos

/-- A cycle has at least two vertices if and only if `v` is not a fixed point of `σ`. -/
theorem one_lt_card_sameCycleFinset_iff (σ : Equiv.Perm V) (v : V) :
    1 < (sameCycleFinset σ v).card ↔ σ v ≠ v := by
  constructor
  · intro hcard hfix
    have hsub : sameCycleFinset σ v = {v} := by
      ext w
      simp only [mem_sameCycleFinset, Finset.mem_singleton]
      exact ⟨fun h ↦ (h.eq_of_left hfix).symm, fun h ↦ h ▸ Equiv.Perm.SameCycle.refl σ v⟩
    rw [hsub, Finset.card_singleton] at hcard
    exact (lt_irrefl 1 hcard).elim
  · intro hne
    refine Finset.one_lt_card.mpr ⟨v, mem_sameCycleFinset.mpr .rfl, σ v, ?_, hne.symm⟩
    exact mem_sameCycleFinset.mpr (Equiv.Perm.sameCycle_apply_right.mpr .rfl)

/-- On a finite type, two vertices lie in the same cycle of `σ` if and only if some power
`(σ ^ k)` with `k < Fintype.card V` carries one to the other. -/
theorem sameCycle_iff_exists_fin_pow (σ : Equiv.Perm V) (v w : V) :
    σ.SameCycle v w ↔ ∃ k : Fin (Fintype.card V), (σ ^ (k : ℕ)) v = w := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    have hcard : ({y | σ.SameCycle v y} : Set V).ncard = Function.minimalPeriod σ v :=
      σ.ncard_setOf_sameCycle v
    have hset : ({y | σ.SameCycle v y} : Set V) = (sameCycleFinset σ v : Set V) := by
      ext y
      simp
    rw [hset, Set.ncard_coe_finset] at hcard
    set p := Function.minimalPeriod σ v
    have hp_pos : 0 < p := by
      rw [← hcard]
      exact card_sameCycleFinset_pos σ v
    have hp_le : p ≤ Fintype.card V := by
      rw [← hcard]
      exact Finset.card_le_univ _
    have hper : (σ ^ p) v = v := by
      rw [← Equiv.Perm.iterate_eq_pow]
      exact Function.isPeriodicPt_minimalPeriod σ v
    have hpow_mul : ∀ q : ℕ, (σ ^ (q * p)) v = v := by
      intro q
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, hper, ih]
    refine ⟨⟨n % p, lt_of_lt_of_le (Nat.mod_lt n hp_pos) hp_le⟩, ?_⟩
    have hdiv := Nat.div_add_mod n p
    calc
      (σ ^ (n % p)) v = (σ ^ (n % p)) ((σ ^ ((n / p) * p)) v) := by rw [hpow_mul]
      _ = (σ ^ (p * (n / p) + n % p)) v := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, mul_comm p, add_comm (n % p)]
      _ = (σ ^ n) v := by rw [hdiv]
      _ = w := hn
  · rintro ⟨k, rfl⟩
    exact ⟨(k : ℕ), rfl⟩

end CycleFinset

section StandardCycle

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- `cycleMin σ v` lies in the same cycle of `σ` as `v`. -/
theorem sameCycle_cycleMin (σ : Equiv.Perm V) (v : V) : σ.SameCycle v (cycleMin σ v) :=
  mem_sameCycleFinset.mp (Finset.min'_mem _ _)

/-- `cycleMin σ v` is at most every vertex `w` in the same cycle of `σ` as `v`. -/
theorem cycleMin_le {σ : Equiv.Perm V} {v w : V} (h : σ.SameCycle v w) :
    cycleMin σ v ≤ w :=
  Finset.min'_le _ _ (mem_sameCycleFinset.mpr h)

/-- `x ≤ cycleMin σ v` if and only if `x` is at most every vertex in the cycle of `v`. -/
theorem le_cycleMin_iff {σ : Equiv.Perm V} {v x : V} :
    x ≤ cycleMin σ v ↔ ∀ w, σ.SameCycle v w → x ≤ w :=
  ⟨fun h _ hw ↦ le_trans h (cycleMin_le hw),
   fun h ↦ Finset.le_min' _ _ _ fun w hw ↦ h w (mem_sameCycleFinset.mp hw)⟩

/-- Vertices in the same cycle have the same `cycleMin`. -/
theorem cycleMin_congr {σ : Equiv.Perm V} {u v : V} (h : σ.SameCycle u v) :
    cycleMin σ u = cycleMin σ v :=
  le_antisymm (cycleMin_le (h.trans (sameCycle_cycleMin σ v)))
    (cycleMin_le (h.symm.trans (sameCycle_cycleMin σ u)))

/-- Characterization of `cycleMin σ v = w`. -/
theorem cycleMin_eq_iff {σ : Equiv.Perm V} {v w : V} :
    cycleMin σ v = w ↔ σ.SameCycle v w ∧ ∀ u, σ.SameCycle v u → w ≤ u := by
  constructor
  · rintro rfl
    exact ⟨sameCycle_cycleMin σ v, fun _ hu ↦ cycleMin_le hu⟩
  · rintro ⟨hw, hmin⟩
    exact le_antisymm (cycleMin_le hw) (le_cycleMin_iff.mpr hmin)

/-- Any vertex `w` in the cycle of `v` other than `cycleMin σ v` is strictly greater than
`cycleMin σ v`. -/
theorem cycleMin_lt_of_ne {σ : Equiv.Perm V} {v w : V} (h : σ.SameCycle v w)
    (hne : w ≠ cycleMin σ v) : cycleMin σ v < w :=
  lt_of_le_of_ne (cycleMin_le h) hne.symm

/-- If `v` is not fixed and `cycleMin σ v = v`, then `v < σ v`. -/
theorem lt_apply_of_cycleMin_eq {σ : Equiv.Perm V} {v : V}
    (hne : σ v ≠ v) (hmin : cycleMin σ v = v) : v < σ v := by
  calc
    v = cycleMin σ v := hmin.symm
    _ < σ v :=
      cycleMin_lt_of_ne (Equiv.Perm.sameCycle_apply_right.mpr .rfl) (by rw [hmin]; exact hne)

/-- If `v` is not fixed and `cycleMin σ v = v`, then `v < σ⁻¹ v`. -/
theorem lt_inv_apply_of_cycleMin_eq {σ : Equiv.Perm V} {v : V}
    (hne : σ v ≠ v) (hmin : cycleMin σ v = v) : v < σ⁻¹ v := by
  calc
    v = cycleMin σ v := hmin.symm
    _ < σ⁻¹ v := by
      refine cycleMin_lt_of_ne (Equiv.Perm.sameCycle_symm_apply_right.mpr .rfl) ?_
      rw [hmin]
      intro h
      exact hne (Equiv.Perm.inv_eq_iff_eq.mp h).symm

/-- `cycleMax σ v` lies in the same cycle of `σ` as `v`. -/
theorem sameCycle_cycleMax (σ : Equiv.Perm V) (v : V) : σ.SameCycle v (cycleMax σ v) :=
  mem_sameCycleFinset.mp (Finset.max'_mem _ _)

/-- Every vertex `w` in the same cycle of `σ` as `v` is at most `cycleMax σ v`. -/
theorem le_cycleMax {σ : Equiv.Perm V} {v w : V} (h : σ.SameCycle v w) :
    w ≤ cycleMax σ v :=
  Finset.le_max' _ _ (mem_sameCycleFinset.mpr h)

/-- Vertices in the same cycle have the same `cycleMax`. -/
theorem cycleMax_congr {σ : Equiv.Perm V} {u v : V} (h : σ.SameCycle u v) :
    cycleMax σ u = cycleMax σ v :=
  le_antisymm (le_cycleMax (h.symm.trans (sameCycle_cycleMax σ u)))
    (le_cycleMax (h.trans (sameCycle_cycleMax σ v)))

/-- Characterization of `cycleMax σ v = w`. -/
theorem cycleMax_eq_iff {σ : Equiv.Perm V} {v w : V} :
    cycleMax σ v = w ↔ σ.SameCycle v w ∧ ∀ u, σ.SameCycle v u → u ≤ w := by
  constructor
  · rintro rfl
    exact ⟨sameCycle_cycleMax σ v, fun _ hu ↦ le_cycleMax hu⟩
  · rintro ⟨hw, hmax⟩
    exact le_antisymm (Finset.max'_le _ _ _ fun u hu ↦ hmax u (mem_sameCycleFinset.mp hu))
      (le_cycleMax hw)

/-- `cycleMin σ v ≤ cycleMax σ v`. -/
theorem cycleMin_le_cycleMax (σ : Equiv.Perm V) (v : V) : cycleMin σ v ≤ cycleMax σ v :=
  cycleMin_le (sameCycle_cycleMax σ v)

/-- `cycleMin σ v < cycleMax σ v` if and only if `v` is not a fixed point of `σ`. -/
theorem cycleMin_lt_cycleMax_iff (σ : Equiv.Perm V) (v : V) :
    cycleMin σ v < cycleMax σ v ↔ σ v ≠ v := by
  constructor
  · intro hlt hfix
    have hmin : cycleMin σ v = v :=
      cycleMin_eq_iff.mpr ⟨.rfl, fun u hu ↦ by rw [← hu.eq_of_left hfix]⟩
    have hmax : cycleMax σ v = v :=
      cycleMax_eq_iff.mpr ⟨.rfl, fun u hu ↦ by rw [← hu.eq_of_left hfix]⟩
    rw [hmin, hmax] at hlt
    exact lt_irrefl v hlt
  · intro hne
    refine lt_of_le_of_ne (cycleMin_le_cycleMax σ v) ?_
    intro heq
    have h1 : cycleMin σ v ≤ v := cycleMin_le .rfl
    have h2 : v ≤ cycleMax σ v := le_cycleMax .rfl
    have h3 : cycleMin σ v ≤ σ v := cycleMin_le (Equiv.Perm.sameCycle_apply_right.mpr .rfl)
    have h4 : σ v ≤ cycleMax σ v := le_cycleMax (Equiv.Perm.sameCycle_apply_right.mpr .rfl)
    have hv : v = cycleMin σ v := le_antisymm (heq ▸ h2) h1
    have hσv : σ v = cycleMin σ v := le_antisymm (heq ▸ h4) h3
    exact hne (hσv.trans hv.symm)

private lemma card_sameCycleFinset_eq_minimalPeriod (σ : Equiv.Perm V) (v : V) :
    (sameCycleFinset σ v).card = Function.minimalPeriod σ (cycleMin σ v) := by
  rw [← Equiv.Perm.ncard_setOf_sameCycle, ← Set.ncard_coe_finset]
  congr 1
  ext w
  simp only [Finset.mem_coe, mem_sameCycleFinset, Set.mem_ofPred_eq]
  have hc := sameCycle_cycleMin σ v
  exact ⟨fun h ↦ hc.symm.trans h, fun h ↦ hc.trans h⟩

private lemma pow_card_sameCycleFinset_cycleMin (σ : Equiv.Perm V) (v : V) :
    (σ ^ (sameCycleFinset σ v).card) (cycleMin σ v) = cycleMin σ v := by
  rw [card_sameCycleFinset_eq_minimalPeriod, ← Equiv.Perm.iterate_eq_pow]
  exact Function.isPeriodicPt_minimalPeriod σ (cycleMin σ v)

/-- Defining equation for `permCycleVertices`. -/
theorem permCycleVertices_def (σ : Equiv.Perm V) (v : V) :
    permCycleVertices σ v =
      List.ofFn fun k : Fin (sameCycleFinset σ v).card ↦ (σ ^ (k : ℕ)) (cycleMin σ v) :=
  rfl

/-- Defining equation for `permCycleStd`. -/
theorem permCycleStd_def (σ : Equiv.Perm V) (v : V) :
    permCycleStd σ v = permCycleVertices σ v ++ [cycleMin σ v] :=
  rfl

/-- Vertices in the same cycle have the same `permCycleVertices` list. -/
theorem permCycleVertices_congr {σ : Equiv.Perm V} {u v : V} (h : σ.SameCycle u v) :
    permCycleVertices σ u = permCycleVertices σ v := by
  apply List.ext_getElem
  · simp [permCycleVertices_def, sameCycleFinset_congr h]
  · intro i hi1 hi2
    simp [permCycleVertices_def, cycleMin_congr h]

/-- Vertices in the same cycle have the same standard representation `permCycleStd`. -/
theorem permCycleStd_congr {σ : Equiv.Perm V} {u v : V} (h : σ.SameCycle u v) :
    permCycleStd σ u = permCycleStd σ v := by
  simp only [permCycleStd_def, permCycleVertices_congr h, cycleMin_congr h]

/-- The length of `permCycleVertices σ v` is `(sameCycleFinset σ v).card`. -/
theorem length_permCycleVertices (σ : Equiv.Perm V) (v : V) :
    (permCycleVertices σ v).length = (sameCycleFinset σ v).card := by
  simp [permCycleVertices_def]

/-- The length of `permCycleStd σ v` is `(sameCycleFinset σ v).card + 1`. -/
theorem length_permCycleStd (σ : Equiv.Perm V) (v : V) :
    (permCycleStd σ v).length = (sameCycleFinset σ v).card + 1 := by
  simp [permCycleStd_def, length_permCycleVertices]

/-- The vertex list `permCycleVertices σ v` has no duplicate entries. -/
theorem permCycleVertices_nodup (σ : Equiv.Perm V) (v : V) :
    (permCycleVertices σ v).Nodup := by
  rw [permCycleVertices_def, List.nodup_ofFn]
  intro i j hij
  have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := (σ : V → V)) (x := cycleMin σ v)
  rw [← card_sameCycleFinset_eq_minimalPeriod] at hinj
  refine Fin.ext (hinj i.isLt j.isLt ?_)
  simpa only [Equiv.Perm.iterate_eq_pow] using hij

/-- A vertex `w` appears in `permCycleVertices σ v` if and only if `σ.SameCycle v w`. -/
@[simp]
theorem mem_permCycleVertices_iff {σ : Equiv.Perm V} {v w : V} :
    w ∈ permCycleVertices σ v ↔ σ.SameCycle v w := by
  classical
  constructor
  · intro hw
    rw [permCycleVertices_def, List.mem_ofFn] at hw
    obtain ⟨k, rfl⟩ := hw
    exact (sameCycle_cycleMin σ v).trans ⟨(k : ℕ), rfl⟩
  · intro hw
    have hsub : (permCycleVertices σ v).toFinset ⊆ sameCycleFinset σ v := by
      intro x hx
      rw [List.mem_toFinset, permCycleVertices_def, List.mem_ofFn] at hx
      obtain ⟨k, rfl⟩ := hx
      exact mem_sameCycleFinset.mpr ((sameCycle_cycleMin σ v).trans ⟨(k : ℕ), rfl⟩)
    have hcard : (sameCycleFinset σ v).card ≤ (permCycleVertices σ v).toFinset.card := by
      rw [List.toFinset_card_of_nodup (permCycleVertices_nodup σ v), length_permCycleVertices]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    rw [← mem_sameCycleFinset, ← heq, List.mem_toFinset] at hw
    exact hw

/-- A vertex `w` appears in `permCycleStd σ v` if and only if `σ.SameCycle v w`. -/
@[simp]
theorem mem_permCycleStd_iff {σ : Equiv.Perm V} {v w : V} :
    w ∈ permCycleStd σ v ↔ σ.SameCycle v w := by
  rw [permCycleStd_def, List.mem_append, List.mem_singleton, mem_permCycleVertices_iff]
  exact ⟨fun h ↦ h.elim id (fun h ↦ h ▸ sameCycle_cycleMin σ v), Or.inl⟩

/-- The `i`-th entry of `permCycleStd σ v` equals `(σ ^ i) (cycleMin σ v)`. -/
theorem getElem_permCycleStd_eq_pow (σ : Equiv.Perm V) (v : V) (i : ℕ)
    (hi : i < (permCycleStd σ v).length) :
    (permCycleStd σ v)[i] = (σ ^ i) (cycleMin σ v) := by
  have h : (permCycleStd σ v)[i]? = some ((σ ^ i) (cycleMin σ v)) := by
    rw [permCycleStd_def]
    rw [length_permCycleStd] at hi
    by_cases hil : i < (sameCycleFinset σ v).card
    · rw [List.getElem?_append_left (by rw [length_permCycleVertices]; exact hil)]
      simp [permCycleVertices_def, hil]
    · have hieq : i = (sameCycleFinset σ v).card := by omega
      rw [List.getElem?_append_right (by rw [length_permCycleVertices]; omega)]
      simp only [length_permCycleVertices, hieq, Nat.sub_self, List.getElem?_cons_zero]
      exact congrArg some (pow_card_sameCycleFinset_cycleMin σ v).symm
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at h
  exact h

/-- Consecutive vertices in `permCycleStd σ v` are linked by `b = σ a`. -/
theorem isChain_permCycleStd (σ : Equiv.Perm V) (v : V) :
    (permCycleStd σ v).IsChain (fun a b ↦ b = σ a) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  rw [getElem_permCycleStd_eq_pow, getElem_permCycleStd_eq_pow, pow_succ', Equiv.Perm.mul_apply]

/-- The first element of `permCycleStd σ v` is `cycleMin σ v`. -/
theorem permCycleStd_head? (σ : Equiv.Perm V) (v : V) :
    (permCycleStd σ v).head? = some (cycleMin σ v) := by
  have hpos : 0 < (permCycleVertices σ v).length := by
    rw [length_permCycleVertices]
    exact card_sameCycleFinset_pos σ v
  cases h : permCycleVertices σ v with
  | nil => simp [h] at hpos
  | cons a l =>
    have ha : a = cycleMin σ v := by
      have h0 := getElem_permCycleStd_eq_pow σ v 0
        (by rw [length_permCycleStd]; exact Nat.zero_lt_succ _)
      simpa [permCycleStd_def, h] using h0
    simp [permCycleStd_def, h, ha]

/-- The last element of `permCycleStd σ v` is `cycleMin σ v`. -/
theorem permCycleStd_getLast? (σ : Equiv.Perm V) (v : V) :
    (permCycleStd σ v).getLast? = some (cycleMin σ v) := by
  simp [permCycleStd_def]

end StandardCycle

/-! ### Increasing and decreasing paths -/

section Paths

variable {V : Type*}

/-- Defining equivalence for `IsIncreasingPath`. -/
theorem isIncreasingPath_def [LT V] (l : List V) :
    IsIncreasingPath l ↔ 2 ≤ l.length ∧ l.IsChain (· < ·) :=
  Iff.rfl

/-- Defining equivalence for `IsDecreasingPath`. -/
theorem isDecreasingPath_def [LT V] (l : List V) :
    IsDecreasingPath l ↔ 2 ≤ l.length ∧ l.IsChain (· > ·) :=
  Iff.rfl

/-- A duplicate-free list `a :: b :: rest` starting with an ascent `a < b` that is not globally
strictly increasing admits a maximal increasing prefix ending at a local peak `j` followed
immediately by a smaller vertex `prev < j`. -/
theorem exists_peak_prefix_of_nodup_not_isChain [LinearOrder V]
    {a b : V} {rest : List V} (hnodup : (a :: b :: rest).Nodup)
    (hab : a < b) (hnot : ¬ (a :: b :: rest).IsChain (· < ·)) :
    ∃ (mid : List V) (j prev : V),
      (a :: mid ++ [j]).IsChain (· < ·) ∧ prev < j ∧
      (a :: mid ++ [j, prev]) <+: (a :: b :: rest) := by
  induction rest generalizing a b with
  | nil => exact (hnot (.cons_cons hab (.singleton b))).elim
  | cons c rest' ih =>
    have hbc_ne : b ≠ c := by
      have hsub := (List.nodup_cons.mp hnodup).2
      intro heq
      rw [heq] at hsub
      exact (List.nodup_cons.mp hsub).1 List.mem_cons_self
    rcases lt_or_gt_of_ne hbc_ne with hbc | hcb
    · have hnot' : ¬ (b :: c :: rest').IsChain (· < ·) :=
        fun h ↦ hnot (.cons_cons hab h)
      obtain ⟨mid, j, prev, hinc, hpj, hpref⟩ :=
        ih (List.nodup_cons.mp hnodup).2 hbc hnot'
      refine ⟨b :: mid, j, prev, .cons_cons hab hinc, hpj, ?_⟩
      simpa only [List.cons_append] using List.cons_prefix_cons.mpr ⟨rfl, hpref⟩
    · exact ⟨[], b, c, .cons_cons hab (.singleton b), hcb, ⟨rest', by simp⟩⟩

end Paths

end

end LinearSubdigraph

end Papers.arxiv_2204_03367
