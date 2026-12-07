module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devansh Jalota, Karthik Gopalakrishnan,
   Navid Azizan, Ramesh Johari, Marco Pavone, "Online Learning for Traffic Routing under Unknown
   Preferences", arXiv:2203.17150 (v1), https://arxiv.org/abs/2203.17150. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_17150.VCGMechanism
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# VCG Tolls and Truthful Preference Elicitation in Parallel Road Networks

Formalizes Appendix B.1 of Jalota, Gopalakrishnan, Azizan, Johari, and Pavone, *Online Learning for
Traffic Routing under Unknown Preferences* (`arXiv:2203.17150v1`), proving that Clarke pivot VCG
payments on parallel road networks with integral capacities coincide with market-clearing edge tolls
inducing the system-optimal assignment as an equilibrium.

## Main declarations

* `Papers.arxiv_2203_17150.IsParallelGraph`,
  `Papers.arxiv_2203_17150.parallelEdgeEquivSimplePath`,
  `Papers.arxiv_2203_17150.walkCost_single`, `Papers.arxiv_2203_17150.pathCost_single`,
  `Papers.arxiv_2203_17150.edgeFlow_parallel_eq_sum`: parallel network model and path identities.
* `Papers.arxiv_2203_17150.parallelVCGFlow`, `Papers.arxiv_2203_17150.parallelVCGTolls`:
  slot-sorted VCG path allocation and market-clearing VCG edge tolls.
* `Papers.arxiv_2203_17150.parallelVCG_isNoOutsideMarketClearing`,
  `Papers.arxiv_2203_17150.parallelVCG_isNoOutsideOptimal`,
  `Papers.arxiv_2203_17150.parallelVCGTolls_eq_vcgPayment`,
  `Papers.arxiv_2203_17150.parallelVCG_truthful_marketClearing_exists`: market-clearing
  equilibrium, system optimality, routed-edge VCG toll identity, and combined truthfulness theorem.
* `Papers.arxiv_2203_17150.exists_parallel_threeUser_twoEdge_vcg_witness`: non-vacuity witness.

## Source correspondence

Appendix B.1 (, Theorem 4 , lines 973–1006) of
`Arxiv_March_2022.tex` (`arXiv:2203.17150v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_17150

open Finset

/-! ### Parallel road network model and simple-path bijection -/

section ParallelGraph

variable {V : Type*}

/-- Directed parallel graph from `s` to `t`: `s ≠ t` and every edge has endpoints `(s, t)`. -/
@[expose]
def IsParallelGraph (Q : V → V → Type*) (s t : V) : Prop :=
  s ≠ t ∧ ∀ ⦃a b : V⦄, Nonempty (Q a b) → a = s ∧ b = t
/-- Definitional unfolding of `IsParallelGraph`. -/
theorem isParallelGraph_def (Q : V → V → Type*) (s t : V) :
    IsParallelGraph Q s t = (s ≠ t ∧ ∀ ⦃a b : V⦄, Nonempty (Q a b) → a = s ∧ b = t) := rfl

variable {Q : V → V → Type*} {s t : V}

@[simp, grind =] theorem isParallelGraph_iff :
    IsParallelGraph Q s t ↔ s ≠ t ∧ ∀ ⦃a b : V⦄, Nonempty (Q a b) → a = s ∧ b = t := Iff.rfl
private lemma exists_eq_single_of_simplePath (hpar : IsParallelGraph Q s t) {b : V}
    (P : TauCeti.SimplePath Q s b) (hb : b = t) :
    ∃ e : Q s t, P = hb.symm ▸ TauCeti.SimplePath.single e hpar.1 := by
  rcases P with ⟨w, hw⟩; cases w with
  | nil => exact absurd hb hpar.1
  | @cons c _ p e =>
    have htb := hb.symm; subst htb; have hsc := (hpar.2 ⟨e⟩).1.symm; subst hsc
    have hp : p = TauCeti.ArrowWalk.nil s :=
      congrArg Subtype.val (TauCeti.SimplePath.eq_nil (⟨p, hw.of_cons⟩ : TauCeti.SimplePath Q s s))
    exact ⟨e, Subtype.ext (by dsimp only; rw [hp]; rfl)⟩

/-- Canonical equivalence between parallel edges `Q s t` and simple directed `(s, t)`-paths. -/
@[expose]
def parallelEdgeEquivSimplePath (hpar : IsParallelGraph Q s t) :
    Q s t ≃ TauCeti.SimplePath Q s t where
  toFun e := TauCeti.SimplePath.single e hpar.1
  invFun P :=
    let _ : Quiver V := ⟨Q⟩
    (fun {b : V} (w : Quiver.Path s b) (hb : b = t) ↦
      match w, hb with | .nil, hb => absurd hb hpar.1 | .cons _ e, rfl => (hpar.2 ⟨e⟩).1 ▸ e)
      P.1 rfl
  left_inv _ := rfl
  right_inv P := by obtain ⟨e, rfl⟩ := exists_eq_single_of_simplePath hpar P rfl; rfl
@[simp] theorem parallelEdgeEquivSimplePath_apply (hpar : IsParallelGraph Q s t) (e : Q s t) :
    parallelEdgeEquivSimplePath hpar e = TauCeti.SimplePath.single e hpar.1 := rfl
@[simp] theorem parallelEdgeEquivSimplePath_symm_single (hpar : IsParallelGraph Q s t) (e : Q s t) :
    (parallelEdgeEquivSimplePath hpar).symm (TauCeti.SimplePath.single e hpar.1) = e := rfl

/-- The walk cost of a single-edge simple path `TauCeti.SimplePath.single e hst` equals `l e`. -/
theorem walkCost_single (l : TauCeti.Assignment Q ℝ) (e : Q s t) (hst : s ≠ t) :
    TauCeti.walkCost l (TauCeti.SimplePath.single e hst).1 = l e := by
  simp [TauCeti.SimplePath.single_val]
/-- The linear user path cost of a single-edge simple path equals `vᵤ * l e + τ e`. -/
@[simp, grind =] theorem pathCost_single (l τ : TauCeti.Assignment Q ℝ) (vᵤ : ℝ) (e : Q s t)
    (hst : s ≠ t) : pathCost l τ vᵤ (TauCeti.SimplePath.single e hst) = vᵤ * l e + τ e := by
  rw [pathCost_def, walkCost_single, walkCost_single]

/-- Aggregate flow on parallel edge `e : Q s t` equals the sum of user flows on its single path. -/
theorem edgeFlow_parallel_eq_sum [Finite V] [∀ a b, Finite (Q a b)] {U : Type*} [Fintype U]
    (hpar : IsParallelGraph Q s t) (f : PathFlow V Q U (fun _ ↦ (s, t))) (e : Q s t) :
    edgeFlow f e = ∑ u : U, f u (TauCeti.SimplePath.single e hpar.1) := by
  classical
  rw [edgeFlow_apply_eq_sum_filter]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hfilt : (TauCeti.simplePathFinset Q s t).filter (fun P ↦ ⟨s, t, e⟩ ∈ P.1.arrows) =
      {TauCeti.SimplePath.single e hpar.1} := by
    ext P; simp only [mem_filter, TauCeti.mem_simplePathFinset, true_and, mem_singleton]
    exact ⟨fun he ↦ Subtype.ext (P.2.eq_cons_of_mem_arrows he),
      by rintro rfl; simp [TauCeti.ArrowWalk.arrows_cons]⟩
  rw [hfilt, Finset.sum_singleton]
/-- On a parallel graph `IsParallelGraph Q s t`, any edge outside `(s, t)` carries zero flow. -/
theorem edgeFlow_parallel_eq_zero_of_ne [Finite V] [∀ a b, Finite (Q a b)] {U : Type*} [Fintype U]
    (hpar : IsParallelGraph Q s t) (f : PathFlow V Q U (fun _ ↦ (s, t))) {a b : V}
    (hne : a ≠ s ∨ b ≠ t) (e : Q a b) : edgeFlow f e = 0 :=
  hne.elim (fun h ↦ False.elim (h (hpar.2 ⟨e⟩).1)) (fun h ↦ False.elim (h (hpar.2 ⟨e⟩).2))
end ParallelGraph

/-! ### Latency-sorted parallel edges, ordered unit slots, and VCG market-clearing theorems -/

section ParallelVCG

variable {V : Type*} {Q : V → V → Type*}

section SlotIndexing
variable (l : TauCeti.Assignment Q ℝ) (s t : V) [Fintype (Q s t)]

/-- Latency-nondecreasing enumeration of parallel `(s, t)`-edges. -/
noncomputable def parallelSortedEdgeEquiv : Fin (Fintype.card (Q s t)) ≃ Q s t :=
  (Tuple.sort (fun m ↦ l ((Fintype.equivFin (Q s t)).symm m))).trans (Fintype.equivFin (Q s t)).symm
private lemma parallelSortedEdgeEquiv_monotone :
    Monotone (fun m ↦ l (parallelSortedEdgeEquiv l s t m)) :=
  Tuple.monotone_sort (fun m ↦ l ((Fintype.equivFin (Q s t)).symm m))

/-- Cumulative prefix capacity preceding sorted parallel edge index `m`. -/
noncomputable def parallelPrefCap (cap : Q s t → ℕ) (m : Fin (Fintype.card (Q s t))) : ℕ :=
  ∑ m' ∈ Iio m, cap (parallelSortedEdgeEquiv l s t m')
private lemma parallelPrefCap_add_le_of_lt (cap : Q s t → ℕ)
    {m₁ m₂ : Fin (Fintype.card (Q s t))} (h : m₁ < m₂) :
    parallelPrefCap l s t cap m₁ + cap (parallelSortedEdgeEquiv l s t m₁) ≤
      parallelPrefCap l s t cap m₂ := by
  have hsub : insert m₁ (Iio m₁) ⊆ Iio m₂ := fun x hx ↦ by
    simp only [mem_insert, mem_Iio] at hx ⊢; exact hx.elim (· ▸ h) (lt_trans · h)
  rw [add_comm, parallelPrefCap,
    ← Finset.sum_insert (f := fun m' ↦ cap (parallelSortedEdgeEquiv l s t m')) (by simp)]
  exact Finset.sum_le_sum_of_subset hsub
private lemma parallelPrefCap_succ_eq (cap : Q s t → ℕ)
    (m : Fin (Fintype.card (Q s t))) (hm : m.1 + 1 < Fintype.card (Q s t)) :
    parallelPrefCap l s t cap ⟨m.1 + 1, hm⟩ =
      parallelPrefCap l s t cap m + cap (parallelSortedEdgeEquiv l s t m) := by
  have hset : Iio (⟨m.1 + 1, hm⟩ : Fin (Fintype.card (Q s t))) = insert m (Iio m) := by
    ext x; simp only [mem_Iio, mem_insert, Fin.lt_def, Fin.ext_iff]; omega
  rw [parallelPrefCap, hset, Finset.sum_insert (by simp), parallelPrefCap, add_comm]

/-- Every slot index `j < ∑ e, cap e` falls in the capacity interval of a sorted parallel edge. -/
theorem exists_parallelSlotEdgeIdx (cap : Q s t → ℕ) {j : ℕ} (hj : j < ∑ e : Q s t, cap e) :
    ∃ m : Fin (Fintype.card (Q s t)), parallelPrefCap l s t cap m ≤ j ∧
      j < parallelPrefCap l s t cap m + cap (parallelSortedEdgeEquiv l s t m) := by
  rw [← Equiv.sum_comp (parallelSortedEdgeEquiv l s t) cap] at hj
  let M := Fintype.card (Q s t)
  have hM : 0 < M := by by_contra h0; exact absurd hj (by simp [M, (by omega : M = 0)])
  let S : Finset (Fin M) := univ.filter (fun m ↦ parallelPrefCap l s t cap m ≤ j)
  have hm0 : (⟨0, hM⟩ : Fin M) ∈ S := mem_filter.mpr ⟨mem_univ _, by
    have hempty : Iio (⟨0, hM⟩ : Fin M) = ∅ := by ext x; simp [Fin.lt_def]
    simp [parallelPrefCap, hempty]⟩
  let m := S.max' ⟨⟨0, hM⟩, hm0⟩
  refine ⟨m, (mem_filter.mp (max'_mem S _)).2, ?_⟩; by_contra hge
  by_cases hm1 : m.1 + 1 < M
  · have hmax := le_max' S ⟨m.1 + 1, hm1⟩ (mem_filter.mpr ⟨mem_univ _,
      by rw [parallelPrefCap_succ_eq l s t cap m hm1]; omega⟩)
    simp only [Fin.le_def] at hmax; omega
  · have huniv : (univ : Finset (Fin M)) = insert m (Iio m) := by
      ext x; simp only [mem_univ, mem_insert, mem_Iio, Fin.lt_def, Fin.ext_iff, true_iff]
      have := x.2; omega
    rw [huniv, Finset.sum_insert (by simp), ← parallelPrefCap] at hj; omega

/-- Parallel `(s, t)`-edge assigned to unit capacity slot `j : Fin (∑ e, cap e)`. -/
noncomputable def parallelSlotEdge (cap : Q s t → ℕ) (j : Fin (∑ e : Q s t, cap e)) : Q s t :=
  parallelSortedEdgeEquiv l s t (exists_parallelSlotEdgeIdx l s t cap j.2).choose
/-- Latency of the parallel `(s, t)`-edge assigned to unit capacity slot `j`. -/
noncomputable def parallelSlotLat (cap : Q s t → ℕ) (j : Fin (∑ e : Q s t, cap e)) : ℝ :=
  l (parallelSlotEdge l s t cap j)
private lemma parallelSlotEdge_eq_iff (cap : Q s t → ℕ)
    (j : Fin (∑ e : Q s t, cap e)) (e : Q s t) :
    parallelSlotEdge l s t cap j = e ↔
      parallelPrefCap l s t cap ((parallelSortedEdgeEquiv l s t).symm e) ≤ j.1 ∧
        j.1 < parallelPrefCap l s t cap ((parallelSortedEdgeEquiv l s t).symm e) + cap e := by
  have hs := (exists_parallelSlotEdgeIdx l s t cap j.2).choose_spec
  refine ⟨fun h ↦ ?_, fun hm ↦ ?_⟩
  · rw [← (parallelSortedEdgeEquiv l s t).eq_symm_apply.mpr h]
    simpa [← h, parallelSlotEdge] using hs
  · dsimp only [parallelSlotEdge]; rw [← (parallelSortedEdgeEquiv l s t).eq_symm_apply]
    have hm' : parallelPrefCap l s t cap ((parallelSortedEdgeEquiv l s t).symm e) ≤ j.1 ∧
        j.1 < parallelPrefCap l s t cap ((parallelSortedEdgeEquiv l s t).symm e) +
          cap (parallelSortedEdgeEquiv l s t ((parallelSortedEdgeEquiv l s t).symm e)) := by
      simpa using hm
    rcases lt_trichotomy (exists_parallelSlotEdgeIdx l s t cap j.2).choose
        ((parallelSortedEdgeEquiv l s t).symm e) with hlt | heq | hgt
    · have := parallelPrefCap_add_le_of_lt l s t cap hlt; omega
    · exact heq
    · have := parallelPrefCap_add_le_of_lt l s t cap hgt; omega
private lemma parallelSlotLat_mono (cap : Q s t → ℕ) : Monotone (parallelSlotLat l s t cap) := by
  intro j₁ j₂ hj; refine parallelSortedEdgeEquiv_monotone l s t ?_; by_contra hnot
  have h1 := (exists_parallelSlotEdgeIdx l s t cap j₁.2).choose_spec
  have h2 := (exists_parallelSlotEdgeIdx l s t cap j₂.2).choose_spec
  have h3 := parallelPrefCap_add_le_of_lt l s t cap (not_le.mp hnot)
  have hjv : j₁.1 ≤ j₂.1 := hj; omega
private lemma parallelPrefCap_add_cap_le_total (cap : Q s t → ℕ) (e : Q s t) :
    parallelPrefCap l s t cap ((parallelSortedEdgeEquiv l s t).symm e) + cap e ≤
      ∑ e' : Q s t, cap e' := by
  rw [← Equiv.sum_comp (parallelSortedEdgeEquiv l s t) cap,
    ← (parallelSortedEdgeEquiv l s t).apply_symm_apply e, parallelPrefCap, add_comm,
    ← Finset.sum_insert (f := fun m' ↦ cap (parallelSortedEdgeEquiv l s t m')) (by simp)]
  exact Finset.sum_le_sum_of_subset (subset_univ _)
end SlotIndexing

/-- Inclusion of user rank `Fin K` into capacity slot `Fin C` when `K ≤ C`. -/
abbrev parallelRankSlot {C K : ℕ} (hKC : K ≤ C) (r : Fin K) : Fin C := ⟨r.1, lt_of_lt_of_le r.2 hKC⟩

/-- Value-of-time nonincreasing enumeration of users `Fin (Fintype.card U) ≃ U`. -/
noncomputable def parallelSortedUserEquiv {U : Type*} [Fintype U] (v : U → ℝ) :
    Fin (Fintype.card U) ≃ U :=
  (Tuple.sortDesc (fun i ↦ v ((Fintype.equivFin U).symm i))).trans (Fintype.equivFin U).symm
private lemma parallelSortedUserEquiv_antitone {U : Type*} [Fintype U] (v : U → ℝ) :
    Antitone (fun r ↦ v (parallelSortedUserEquiv v r)) :=
  Tuple.antitone_sortDesc (fun i ↦ v ((Fintype.equivFin U).symm i))

/-- Externality price of unit capacity slot `j` induced by ordered users `uEquiv`. -/
noncomputable def parallelSlotPrice (l : TauCeti.Assignment Q ℝ) (s t : V) [Fintype (Q s t)]
    (cap : Q s t → ℕ) {K : ℕ} (hKC : K ≤ ∑ e : Q s t, cap e) {W : Type*} (vW : W → ℝ)
    (uEquiv : Fin K ≃ W) (j : ℕ) : ℝ :=
  ∑ i ∈ Ico j (K - 1), if hi : i + 1 < K then vW (uEquiv ⟨i + 1, hi⟩) *
    (parallelSlotLat l s t cap (parallelRankSlot hKC ⟨i + 1, hi⟩) -
      parallelSlotLat l s t cap (parallelRankSlot hKC ⟨i, lt_trans (lt_add_one i) hi⟩)) else 0

/-- Binary path flow routing each user `w : W` to the parallel edge of slot `uEquiv.symm w`. -/
noncomputable def parallelSlotFlowOfEquiv (N : RoadNetwork V Q) (s t : V) [Fintype (Q s t)]
    (hpar : IsParallelGraph Q s t) (cap : Q s t → ℕ) {K : ℕ} (hKC : K ≤ ∑ e : Q s t, cap e)
    {W : Type*} (uEquiv : Fin K ≃ W) : PathFlow V Q W (fun _ ↦ (s, t)) := by
  classical
  exact fun w P ↦ if P = TauCeti.SimplePath.single
    (parallelSlotEdge N.latency s t cap (parallelRankSlot hKC (uEquiv.symm w))) hpar.1 then 1 else 0
private lemma edgeFlow_parallelSlotFlowOfEquiv_eq_card [Finite V] [∀ a b, Fintype (Q a b)]
    {s t : V} [DecidableEq (Q s t)] (N : RoadNetwork V Q) (hpar : IsParallelGraph Q s t)
    (cap : Q s t → ℕ) {K : ℕ} (hKC : K ≤ ∑ e : Q s t, cap e) {W : Type*} [Fintype W]
    (uEquiv : Fin K ≃ W) (e : Q s t) :
    edgeFlow (parallelSlotFlowOfEquiv N s t hpar cap hKC uEquiv) e =
      ((univ.filter fun r : Fin K ↦
        parallelSlotEdge N.latency s t cap (parallelRankSlot hKC r) = e).card : ℝ) := by
  rw [edgeFlow_parallel_eq_sum hpar, ← Equiv.sum_comp uEquiv, card_eq_sum_ones, Nat.cast_sum,
    Nat.cast_one, sum_filter]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  dsimp only [parallelSlotFlowOfEquiv]; rw [uEquiv.symm_apply_apply]
  by_cases he : parallelSlotEdge N.latency s t cap (parallelRankSlot hKC r) = e
  · simp [he]
  · have hne : TauCeti.SimplePath.single e hpar.1 ≠ TauCeti.SimplePath.single
        (parallelSlotEdge N.latency s t cap (parallelRankSlot hKC r)) hpar.1 :=
      fun h ↦ he ((parallelEdgeEquivSimplePath hpar).injective h).symm
    simp [he, hne]

/-- Every slot-indexed user permutation `uEquiv` induces a feasible no-outside-option flow. -/
theorem parallelSlotFlowOfEquiv_isNoOutsideFeasible [Finite V] [∀ a b, Fintype (Q a b)]
    (N : RoadNetwork V Q) {s t : V} (hpar : IsParallelGraph Q s t) (cap : Q s t → ℕ)
    (hcap : ∀ e : Q s t, N.capacity e = (cap e : ℝ)) {K : ℕ} (hKC : K ≤ ∑ e : Q s t, cap e)
    {W : Type*} [Fintype W] (uEquiv : Fin K ≃ W) :
    IsNoOutsideFeasible N (fun _ ↦ (s, t)) (parallelSlotFlowOfEquiv N s t hpar cap hKC uEquiv) := by
  classical
  have hbin : IsBinaryFlow (fun _ ↦ (s, t)) (parallelSlotFlowOfEquiv N s t hpar cap hKC uEquiv) 0 :=
    ⟨fun _ _ ↦ by dsimp only [parallelSlotFlowOfEquiv]; split_ifs <;> simp, fun _ ↦ Or.inl rfl⟩
  have hunit : IsUnitSumFlow (fun _ ↦ (s, t))
      (parallelSlotFlowOfEquiv N s t hpar cap hKC uEquiv) 0 := fun w ↦ by
    simp only [Pi.zero_apply, add_zero]
    let P₀ := TauCeti.SimplePath.single
      (parallelSlotEdge N.latency s t cap (parallelRankSlot hKC (uEquiv.symm w))) hpar.1
    rw [Finset.sum_eq_single P₀]
    · simp [parallelSlotFlowOfEquiv, P₀]
    · exact fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne
    · exact fun hnot ↦ absurd (TauCeti.mem_simplePathFinset P₀) hnot
  refine ⟨⟨hunit, hbin.nonneg, hbin.outside_nonneg, fun a b e ↦ ?_⟩, hbin⟩
  obtain ⟨has, hbt⟩ := hpar.2 ⟨e⟩; have hsa := has.symm; have htb := hbt.symm; subst hsa htb
  rw [edgeFlow_parallelSlotFlowOfEquiv_eq_card N hpar cap hKC uEquiv e, hcap e]
  exact_mod_cast (by
    let p := parallelPrefCap N.latency s t cap ((parallelSortedEdgeEquiv N.latency s t).symm e)
    have hle := card_le_card_of_injOn (s := univ.filter fun r : Fin K ↦
        parallelSlotEdge N.latency s t cap (parallelRankSlot hKC r) = e) (t := Ico p (p + cap e))
      Fin.val (fun r hr ↦ mem_Ico.mpr
        ((parallelSlotEdge_eq_iff N.latency s t cap _ e).mp (mem_filter.mp hr).2))
      (fun _ _ _ _ hval ↦ Fin.ext hval)
    simpa using hle)

/-- Slot-sorted VCG path allocation rule on a parallel network `N` with integral capacities. -/
noncomputable def parallelVCGFlow [Finite V] [∀ a b, Fintype (Q a b)] (N : RoadNetwork V Q)
    (s t : V) (hpar : IsParallelGraph Q s t) {U : Type*} [Fintype U] (cap : Q s t → ℕ)
    (hcap : ∀ e : Q s t, N.capacity e = (cap e : ℝ)) (hcard : Fintype.card U ≤ ∑ e : Q s t, cap e)
    (v : U → ℝ) : PathFlow V Q U (fun _ ↦ (s, t)) := by
  classical
  exact if ∀ u, 0 ≤ v u then
    parallelSlotFlowOfEquiv N s t hpar cap hcard (parallelSortedUserEquiv v)
  else (exists_isNoOutsideOptimal v ⟨_, parallelSlotFlowOfEquiv_isNoOutsideFeasible N hpar cap hcap
    hcard (parallelSortedUserEquiv v)⟩).choose

/-- Edge toll assignment induced by ordered user permutation `uEquiv`. -/
noncomputable def parallelTollsOfEquiv (N : RoadNetwork V Q) (s t : V) [Fintype (Q s t)]
    (cap : Q s t → ℕ) {K : ℕ} (hKC : K ≤ ∑ e : Q s t, cap e) {W : Type*} (vW : W → ℝ)
    (uEquiv : Fin K ≃ W) : TauCeti.Assignment Q ℝ := by
  classical
  exact fun a b e ↦ if h : a = s ∧ b = t then
    let e' : Q s t := h.1 ▸ h.2 ▸ e
    if 0 < cap e' then parallelSlotPrice N.latency s t cap hKC vW uEquiv
      (parallelPrefCap N.latency s t cap ((parallelSortedEdgeEquiv N.latency s t).symm e'))
    else if hK : 0 < K then vW (uEquiv ⟨0, hK⟩) *
      parallelSlotLat N.latency s t cap (parallelRankSlot hKC ⟨K - 1, Nat.sub_lt hK one_pos⟩) +
      parallelSlotPrice N.latency s t cap hKC vW uEquiv 0 else 0
  else 0

/-- Market-clearing VCG edge tolls on a parallel network `N` with integral capacities `cap`. -/
noncomputable def parallelVCGTolls (N : RoadNetwork V Q) (s t : V) [Fintype (Q s t)]
    {U : Type*} [Fintype U] (cap : Q s t → ℕ) (hcard : Fintype.card U ≤ ∑ e : Q s t, cap e)
    (v : U → ℝ) : TauCeti.Assignment Q ℝ :=
  parallelTollsOfEquiv N s t cap hcard v (parallelSortedUserEquiv v)
private lemma parallelVCGFlow_of_nonneg [Finite V] [∀ a b, Fintype (Q a b)] (N : RoadNetwork V Q)
    (s t : V) (hpar : IsParallelGraph Q s t) {U : Type*} [Fintype U] (cap : Q s t → ℕ)
    (hcap : ∀ e : Q s t, N.capacity e = (cap e : ℝ)) (hcard : Fintype.card U ≤ ∑ e : Q s t, cap e)
    {v : U → ℝ} (hv : ∀ u, 0 ≤ v u) :
    parallelVCGFlow N s t hpar cap hcap hcard v =
      parallelSlotFlowOfEquiv N s t hpar cap hcard (parallelSortedUserEquiv v) :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd hv hnot

section SlotTollLemmas

variable {s t : V} [Fintype (Q s t)] {cap : Q s t → ℕ} {K : ℕ} (hKC : K ≤ ∑ e : Q s t, cap e)
  {W : Type*}

private lemma parallelTollsOfEquiv_apply_pos (N : RoadNetwork V Q) (vW : W → ℝ)
    (uEquiv : Fin K ≃ W) (e : Q s t) (hpos : 0 < cap e) :
    parallelTollsOfEquiv N s t cap hKC vW uEquiv e =
      parallelSlotPrice N.latency s t cap hKC vW uEquiv
        (parallelPrefCap N.latency s t cap ((parallelSortedEdgeEquiv N.latency s t).symm e)) := by
  simp [parallelTollsOfEquiv, hpos]
private lemma parallelTollsOfEquiv_apply_zero (N : RoadNetwork V Q) (vW : W → ℝ)
    (uEquiv : Fin K ≃ W) (e : Q s t) (hzero : ¬(0 < cap e)) :
    parallelTollsOfEquiv N s t cap hKC vW uEquiv e =
      if hK : 0 < K then vW (uEquiv ⟨0, hK⟩) *
        parallelSlotLat N.latency s t cap (parallelRankSlot hKC ⟨K - 1, Nat.sub_lt hK one_pos⟩) +
        parallelSlotPrice N.latency s t cap hKC vW uEquiv 0 else 0 := by
  simp [parallelTollsOfEquiv, hzero]
private lemma parallelSlotPrice_nonneg (l : TauCeti.Assignment Q ℝ) {vW : W → ℝ}
    (hvW : ∀ w, 0 ≤ vW w) (uEquiv : Fin K ≃ W) (j : ℕ) :
    0 ≤ parallelSlotPrice l s t cap hKC vW uEquiv j :=
  Finset.sum_nonneg fun i _ ↦ by
    split_ifs
    · exact mul_nonneg (hvW _) (sub_nonneg.mpr (parallelSlotLat_mono l s t cap (Nat.le_succ i)))
    · exact le_rfl
private lemma parallelSlotPrice_step (l : TauCeti.Assignment Q ℝ) (vW : W → ℝ)
    (uEquiv : Fin K ≃ W) (j : ℕ) (hj : j + 1 < ∑ e : Q s t, cap e) :
    parallelSlotPrice l s t cap hKC vW uEquiv j -
      parallelSlotPrice l s t cap hKC vW uEquiv (j + 1) =
      (if hjK : j + 1 < K then vW (uEquiv ⟨j + 1, hjK⟩) else 0) *
        (parallelSlotLat l s t cap ⟨j + 1, hj⟩ -
          parallelSlotLat l s t cap ⟨j, lt_trans (lt_add_one j) hj⟩) := by
  dsimp only [parallelSlotPrice]; by_cases hjK : j + 1 < K
  · rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : j < K - 1)]; simp only [hjK, ↓reduceDIte]; ring
  · simp [Ico_eq_empty (by omega : ¬(j < K - 1)), Ico_eq_empty (by omega : ¬(j + 1 < K - 1)), hjK]
private lemma parallelSlotPrice_eq_pref_of_slotEdge_eq (l : TauCeti.Assignment Q ℝ) (vW : W → ℝ)
    (uEquiv : Fin K ≃ W) (j : Fin (∑ e : Q s t, cap e)) (e : Q s t)
    (he : parallelSlotEdge l s t cap j = e) :
    parallelSlotPrice l s t cap hKC vW uEquiv j.1 =
      parallelSlotPrice l s t cap hKC vW uEquiv
        (parallelPrefCap l s t cap ((parallelSortedEdgeEquiv l s t).symm e)) := by
  obtain ⟨hlo, hhi⟩ := (parallelSlotEdge_eq_iff l s t cap j e).mp he
  dsimp only [parallelSlotPrice]
  refine Finset.sum_subset (Ico_subset_Ico_left hlo) fun i hi hnot ↦ ?_
  have hiIco := mem_Ico.mp hi; have hij : i < j.1 := by simp only [mem_Ico] at hnot; omega
  have hiK : i + 1 < K := by omega
  simp only [hiK, ↓reduceDIte]
  have he0 : parallelSlotEdge l s t cap (parallelRankSlot hKC ⟨i, lt_trans (lt_add_one i) hiK⟩) =
      e := (parallelSlotEdge_eq_iff l s t cap _ e).mpr ⟨hiIco.1, by dsimp [parallelRankSlot]; omega⟩
  have he1 : parallelSlotEdge l s t cap (parallelRankSlot hKC ⟨i + 1, hiK⟩) = e :=
    (parallelSlotEdge_eq_iff l s t cap _ e).mpr
      ⟨by dsimp [parallelRankSlot]; omega, by dsimp [parallelRankSlot]; omega⟩
  simp [parallelSlotLat, he0, he1]

end SlotTollLemmas

private lemma slot_telescoping {C : ℕ} (lat : Fin C → ℝ) (hlat : Monotone lat) (price μ : ℕ → ℝ)
    (hstep : ∀ j (hj : j + 1 < C),
      price j - price (j + 1) = μ j * (lat ⟨j + 1, hj⟩ - lat ⟨j, lt_trans (lt_add_one j) hj⟩))
    (s : Fin C) (v_u : ℝ) (hright : ∀ j, s.1 ≤ j → j + 1 < C → μ j ≤ v_u)
    (hleft : ∀ j, j < s.1 → v_u ≤ μ j) (j₂ : Fin C) :
    v_u * lat s + price s.1 ≤ v_u * lat j₂ + price j₂.1 := by
  rcases le_total s.1 j₂.1 with hsj | hjs
  · have haux : ∀ k, s.1 ≤ k → ∀ hk : k < C,
        v_u * lat s + price s.1 ≤ v_u * lat ⟨k, hk⟩ + price k := fun k hsk ↦
      Nat.le_induction (fun _ ↦ le_rfl) (fun n hsn ih hn1 ↦ by
        have hn : n < C := lt_trans (lt_add_one n) hn1
        have hmul := mul_le_mul_of_nonneg_right (hright n hsn hn1)
          (sub_nonneg.mpr (hlat (Nat.le_succ n)) : 0 ≤ lat ⟨n + 1, hn1⟩ - lat ⟨n, hn⟩)
        linarith [ih hn, hstep n hn1]) k hsk
    exact haux j₂.1 hsj j₂.2
  · have haux : ∀ k, j₂.1 ≤ k → k ≤ s.1 → ∀ hk : k < C,
        v_u * lat ⟨k, hk⟩ + price k ≤ v_u * lat j₂ + price j₂.1 := fun k hjk ↦
      Nat.le_induction (fun _ _ ↦ le_rfl) (fun n _ ih hns1 hn1 ↦ by
        have hn : n < C := lt_trans (lt_add_one n) hn1
        have hmul := mul_le_mul_of_nonneg_right (hleft n (Nat.lt_of_succ_le hns1))
          (sub_nonneg.mpr (hlat (Nat.le_succ n)) : 0 ≤ lat ⟨n + 1, hn1⟩ - lat ⟨n, hn⟩)
        linarith [ih (Nat.le_of_succ_le hns1) hn, hstep n hn1]) k hjk
    exact haux s.1 hjs le_rfl s.2
private lemma slotMarketClearing_of_antitoneEquiv [Fintype V] [∀ a b, Fintype (Q a b)]
    (N : RoadNetwork V Q) {s t : V} (hpar : IsParallelGraph Q s t) (cap : Q s t → ℕ)
    (hcap : ∀ e : Q s t, N.capacity e = (cap e : ℝ)) {K : ℕ} (hKC : K ≤ ∑ e : Q s t, cap e)
    {W : Type*} [Fintype W] {vW : W → ℝ} (hvW : ∀ w, 0 ≤ vW w) (uEquiv : Fin K ≃ W)
    (hant : Antitone (fun r ↦ vW (uEquiv r))) :
    IsNoOutsideMarketClearing N (fun _ ↦ (s, t)) vW (parallelTollsOfEquiv N s t cap hKC vW uEquiv)
      (parallelSlotFlowOfEquiv N s t hpar cap hKC uEquiv) := by
  classical
  have hfeas := parallelSlotFlowOfEquiv_isNoOutsideFeasible N hpar cap hcap hKC uEquiv
  rw [isNoOutsideMarketClearing_def, isNoOutsideEquilibrium_def]
  refine ⟨⟨hfeas.to_isBinaryFlow, hfeas.to_isUnitSumFlow, fun w P hP Q' ↦ ?_⟩,
    fun a b e ↦ ?_, hfeas.capacity_le, fun a b e hlt ↦ ?_⟩
  · let r := uEquiv.symm w; let j₁ := parallelRankSlot hKC r
    let e₁ := parallelSlotEdge N.latency s t cap j₁
    have hP_eq : P = TauCeti.SimplePath.single e₁ hpar.1 := by
      dsimp only [parallelSlotFlowOfEquiv] at hP
      split_ifs at hP with hPe; exacts [hPe, by norm_num at hP]
    let e₂ := (parallelEdgeEquivSimplePath hpar).symm Q'
    have hQ_eq : Q' = TauCeti.SimplePath.single e₂ hpar.1 :=
      ((parallelEdgeEquivSimplePath hpar).apply_symm_apply Q').symm
    rw [hP_eq, hQ_eq, pathCost_single, pathCost_single, ← uEquiv.apply_symm_apply w]
    have hcap_e₁ : 0 < cap e₁ := by
      have := (parallelSlotEdge_eq_iff N.latency s t cap j₁ e₁).mp rfl; omega
    rw [parallelTollsOfEquiv_apply_pos hKC N vW uEquiv e₁ hcap_e₁,
      ← parallelSlotPrice_eq_pref_of_slotEdge_eq hKC N.latency vW uEquiv j₁ e₁ rfl]
    change vW (uEquiv r) * parallelSlotLat N.latency s t cap j₁ + _ ≤ _
    by_cases hcap_e₂ : 0 < cap e₂
    · let p₂ := parallelPrefCap N.latency s t cap ((parallelSortedEdgeEquiv N.latency s t).symm e₂)
      let j₂ : Fin (∑ e : Q s t, cap e) :=
        ⟨p₂, lt_of_lt_of_le (by omega) (parallelPrefCap_add_cap_le_total N.latency s t cap e₂)⟩
      have he₂ :=
        (parallelSlotEdge_eq_iff N.latency s t cap j₂ e₂).mpr ⟨le_rfl, by dsimp [j₂]; omega⟩
      rw [parallelTollsOfEquiv_apply_pos hKC N vW uEquiv e₂ hcap_e₂,
        (by simp [parallelSlotLat, he₂] : N.latency e₂ = parallelSlotLat N.latency s t cap j₂)]
      exact slot_telescoping (parallelSlotLat N.latency s t cap)
        (parallelSlotLat_mono N.latency s t cap)
        (parallelSlotPrice N.latency s t cap hKC vW uEquiv)
        (fun j ↦ if hjK : j + 1 < K then vW (uEquiv ⟨j + 1, hjK⟩) else 0)
        (parallelSlotPrice_step hKC N.latency vW uEquiv) j₁ (vW (uEquiv r))
        (fun j hsj _ ↦ by
          split_ifs with hjK
          · exact hant (by simp only [Fin.le_def]; dsimp [j₁] at hsj; omega)
          · exact hvW _)
        (fun j hjs ↦ by
          have hjK : j + 1 < K := lt_of_le_of_lt (Nat.succ_le_of_lt hjs) r.2
          simp only [hjK, ↓reduceDIte]
          exact hant (by simp only [Fin.le_def]; dsimp [j₁] at hjs; omega)) j₂
    · rw [parallelTollsOfEquiv_apply_zero hKC N vW uEquiv e₂ hcap_e₂]
      have hK : 0 < K := pos_of_gt r.2; split
      · next =>
        have hv_le : vW (uEquiv r) ≤ vW (uEquiv ⟨0, hK⟩) :=
          hant (Nat.zero_le r.1 : (⟨0, hK⟩ : Fin K) ≤ r)
        have hlat_le : parallelSlotLat N.latency s t cap j₁ ≤
            parallelSlotLat N.latency s t cap
              (parallelRankSlot hKC ⟨K - 1, Nat.sub_lt hK one_pos⟩) :=
          parallelSlotLat_mono N.latency s t cap (by simp only [Fin.le_def, j₁]; have := r.2; omega)
        have hmul_le := mul_le_mul hv_le hlat_le (N.latency_nonneg _) (hvW _)
        have hsp_le : parallelSlotPrice N.latency s t cap hKC vW uEquiv j₁.1 ≤
            parallelSlotPrice N.latency s t cap hKC vW uEquiv 0 :=
          sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left (Nat.zero_le _)) fun i _ _ ↦ by
            split_ifs
            · exact mul_nonneg (hvW _)
                (sub_nonneg.mpr (parallelSlotLat_mono N.latency s t cap (Nat.le_succ i)))
            · exact le_rfl
        linarith [mul_nonneg (hvW (uEquiv r)) (N.latency_nonneg e₂)]
      · next hnot => exact absurd hK hnot
  · obtain ⟨has, hbt⟩ := hpar.2 ⟨e⟩; have hsa := has.symm; have htb := hbt.symm; subst hsa htb
    by_cases hpos : 0 < cap e
    · rw [parallelTollsOfEquiv_apply_pos hKC N vW uEquiv e hpos]
      exact parallelSlotPrice_nonneg hKC N.latency hvW uEquiv _
    · rw [parallelTollsOfEquiv_apply_zero hKC N vW uEquiv e hpos]; split_ifs
      · exact add_nonneg (mul_nonneg (hvW _) (N.latency_nonneg _))
          (parallelSlotPrice_nonneg hKC N.latency hvW uEquiv 0)
      · exact le_rfl
  · obtain ⟨has, hbt⟩ := hpar.2 ⟨e⟩; have hsa := has.symm; have htb := hbt.symm; subst hsa htb
    rw [edgeFlow_parallelSlotFlowOfEquiv_eq_card N hpar cap hKC uEquiv e, hcap e] at hlt
    have hlt_nat : (univ.filter fun r : Fin K ↦
        parallelSlotEdge N.latency s t cap (parallelRankSlot hKC r) = e).card < cap e :=
      Nat.cast_lt.mp hlt
    rw [parallelTollsOfEquiv_apply_pos hKC N vW uEquiv e (by omega)]
    let p := parallelPrefCap N.latency s t cap ((parallelSortedEdgeEquiv N.latency s t).symm e)
    have hK_lt : K < p + cap e := by
      by_contra hge
      have hsub : Ico p (p + cap e) ⊆ (univ.filter fun r : Fin K ↦
          parallelSlotEdge N.latency s t cap (parallelRankSlot hKC r) = e).image Fin.val :=
        fun x hx ↦ mem_image.mpr ⟨⟨x, by have := mem_Ico.mp hx; omega⟩, mem_filter.mpr
          ⟨mem_univ _, (parallelSlotEdge_eq_iff N.latency s t cap _ e).mpr (mem_Ico.mp hx)⟩, rfl⟩
      have hcap_le : cap e ≤ (Ico p (p + cap e)).card := by simp
      have h2 := (card_le_card hsub).trans card_image_le; omega
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hiIco := mem_Ico.mp hi; have hiK : i + 1 < K := by omega
    simp only [hiK, ↓reduceDIte]
    have he0 : parallelSlotEdge N.latency s t cap
        (parallelRankSlot hKC ⟨i, lt_trans (lt_add_one i) hiK⟩) = e :=
      (parallelSlotEdge_eq_iff N.latency s t cap _ e).mpr
        ⟨hiIco.1, by dsimp [parallelRankSlot]; omega⟩
    have he1 : parallelSlotEdge N.latency s t cap (parallelRankSlot hKC ⟨i + 1, hiK⟩) = e :=
      (parallelSlotEdge_eq_iff N.latency s t cap _ e).mpr
        ⟨by dsimp [parallelRankSlot]; omega, by dsimp [parallelRankSlot]; omega⟩
    simp [parallelSlotLat, he0, he1]

/-- Market-clearing equilibrium property of `parallelVCGTolls` and `parallelVCGFlow` when
`v ≥ 0`. -/
theorem parallelVCG_isNoOutsideMarketClearing [Fintype V] [∀ a b, Fintype (Q a b)]
    (N : RoadNetwork V Q) {s t : V} (hpar : IsParallelGraph Q s t) {U : Type*} [Fintype U]
    (cap : Q s t → ℕ) (hcap : ∀ e : Q s t, N.capacity e = (cap e : ℝ))
    (hcard : Fintype.card U ≤ ∑ e : Q s t, cap e) (v : U → ℝ) (hv : ∀ u, 0 ≤ v u) :
    IsNoOutsideMarketClearing N (fun _ ↦ (s, t)) v
      (parallelVCGTolls N s t cap hcard v) (parallelVCGFlow N s t hpar cap hcap hcard v) := by
  rw [parallelVCGFlow_of_nonneg N s t hpar cap hcap hcard hv]
  exact slotMarketClearing_of_antitoneEquiv N hpar cap hcap hcard hv
    (parallelSortedUserEquiv v) (parallelSortedUserEquiv_antitone v)

/-- System optimality of `parallelVCGFlow` for every value-of-time profile `v : U → ℝ`. -/
theorem parallelVCG_isNoOutsideOptimal [Finite V] [∀ a b, Fintype (Q a b)]
    (N : RoadNetwork V Q) {s t : V} (hpar : IsParallelGraph Q s t) {U : Type*} [Fintype U]
    (cap : Q s t → ℕ) (hcap : ∀ e : Q s t, N.capacity e = (cap e : ℝ))
    (hcard : Fintype.card U ≤ ∑ e : Q s t, cap e) (v : U → ℝ) :
    IsNoOutsideOptimal N (fun _ ↦ (s, t)) v (parallelVCGFlow N s t hpar cap hcap hcard v) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hv : ∀ u, 0 ≤ v u
  · exact isNoOutsideOptimal_of_isNoOutsideMarketClearing
      (parallelVCG_isNoOutsideMarketClearing N hpar cap hcap hcard v hv)
  · dsimp only [parallelVCGFlow]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv]
    exact (exists_isNoOutsideOptimal v ⟨_, parallelSlotFlowOfEquiv_isNoOutsideFeasible N hpar cap
      hcap hcard (parallelSortedUserEquiv v)⟩).choose_spec

private def skipRank {K : ℕ} (r : Fin K) (i : Fin (K - 1)) : Fin K :=
  if i.1 < r.1 then ⟨i.1, lt_trans i.2 (Nat.sub_lt (pos_of_gt r.2) one_pos)⟩
  else ⟨i.1 + 1, by have := i.2; have := r.2; omega⟩
private lemma skipRank_ne {K : ℕ} (r : Fin K) (i : Fin (K - 1)) : skipRank r i ≠ r := by
  have := i.2; have := r.2; dsimp only [skipRank]
  split_ifs <;> intro heq <;> have hval := congrArg Fin.val heq <;> simp only at hval <;> omega
private lemma skipRank_strictMono {K : ℕ} (r : Fin K) : StrictMono (skipRank r) := by
  intro i₁ i₂ hi; have hi_lt : i₁.1 < i₂.1 := hi
  dsimp only [skipRank]; split_ifs <;> simp only [Fin.lt_def] <;> omega
private def equivWithoutUser {U : Type*} {K : ℕ} (uEquiv : Fin K ≃ U) (u : U) :
    Fin (K - 1) ≃ {u' : U // u' ≠ u} where
  toFun i := ⟨uEquiv (skipRank (uEquiv.symm u) i), fun h ↦
    skipRank_ne (uEquiv.symm u) i (uEquiv.eq_symm_apply.mpr h)⟩
  invFun u' :=
    let q := uEquiv.symm u'.1
    if hlt : q.1 < (uEquiv.symm u).1 then ⟨q.1, by have := (uEquiv.symm u).2; omega⟩
    else ⟨q.1 - 1, by
      have := q.2
      have : q.1 ≠ (uEquiv.symm u).1 := Fin.val_ne_of_ne fun h ↦ u'.2 (uEquiv.symm.injective h)
      omega⟩
  left_inv i := by
    simp only [uEquiv.symm_apply_apply]; by_cases hi : i.1 < (uEquiv.symm u).1
    · simp [skipRank, hi]
    · have hnot : ¬(i.1 + 1 < (uEquiv.symm u).1) := by omega
      simp [skipRank, hi, hnot]
  right_inv u' := by
    have hne : (uEquiv.symm u'.1).1 ≠ (uEquiv.symm u).1 :=
      Fin.val_ne_of_ne fun h ↦ u'.2 (uEquiv.symm.injective h)
    ext; by_cases hlt : (uEquiv.symm u'.1).1 < (uEquiv.symm u).1
    · simp [skipRank, hlt]
    · have hnot : ¬((uEquiv.symm u'.1).1 - 1 < (uEquiv.symm u).1) := by omega
      simp only [hlt, ↓reduceDIte, skipRank, hnot, ↓reduceIte]
      have hbound : (uEquiv.symm u'.1).1 - 1 + 1 < K := by have := (uEquiv.symm u'.1).2; omega
      have heq : (⟨(uEquiv.symm u'.1).1 - 1 + 1, hbound⟩ : Fin K) = uEquiv.symm u'.1 := by
        ext; dsimp only; omega
      rw [heq, uEquiv.apply_symm_apply]

/-- Exact agreement between `parallelVCGTolls` and Clarke pivot VCG payments on routed edges. -/
theorem parallelVCGTolls_eq_vcgPayment [Finite V] [∀ a b, Fintype (Q a b)]
    (N : RoadNetwork V Q) {s t : V} (hpar : IsParallelGraph Q s t) {U : Type*} [Fintype U]
    (cap : Q s t → ℕ) (hcap : ∀ e : Q s t, N.capacity e = (cap e : ℝ))
    (hcard : Fintype.card U ≤ ∑ e : Q s t, cap e) (v : U → ℝ) (hv : ∀ u', 0 ≤ v u')
    (u : U) (e : Q s t)
    (hroute :
      parallelVCGFlow N s t hpar cap hcap hcard v u (TauCeti.SimplePath.single e hpar.1) = 1) :
    parallelVCGTolls N s t cap hcard v e =
      vcgPayment N (fun _ ↦ (s, t)) v (parallelVCGFlow N s t hpar cap hcap hcard v) u := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype {u' : U // u' ≠ u} := Fintype.ofFinite _
  let K := Fintype.card U; let r : Fin K := (parallelSortedUserEquiv v).symm u
  let j_r := parallelRankSlot hcard r
  have he_eq : e = parallelSlotEdge N.latency s t cap j_r := by
    rw [parallelVCGFlow_of_nonneg N s t hpar cap hcap hcard hv] at hroute
    dsimp only [parallelSlotFlowOfEquiv] at hroute
    split_ifs at hroute with hPe
    exacts [(parallelEdgeEquivSimplePath hpar).injective hPe, by norm_num at hroute]
  have hcap_pos : 0 < cap e := by
    have := (parallelSlotEdge_eq_iff N.latency s t cap j_r e).mp he_eq.symm; omega
  have hτ_eq : parallelVCGTolls N s t cap hcard v e =
      parallelSlotPrice N.latency s t cap hcard v (parallelSortedUserEquiv v) r.1 := by
    rw [parallelVCGTolls, parallelTollsOfEquiv_apply_pos hcard N v _ e hcap_pos,
      parallelSlotPrice_eq_pref_of_slotEdge_eq hcard N.latency v _ j_r e he_eq.symm]
  let hKC_m : K - 1 ≤ ∑ e' : Q s t, cap e' := le_trans (Nat.sub_le K 1) hcard
  let uEqM := equivWithoutUser (parallelSortedUserEquiv v) u
  let f_minus := parallelSlotFlowOfEquiv N s t hpar cap hKC_m uEqM
  have hf_m : IsNoOutsideOptimal N (odWithout (fun _ ↦ (s, t)) u) (vWithout v u) f_minus :=
    isNoOutsideOptimal_of_isNoOutsideMarketClearing
      (slotMarketClearing_of_antitoneEquiv N hpar cap hcap hKC_m (fun u' ↦ hv u'.1) uEqM
        fun _ _ hi ↦ parallelSortedUserEquiv_antitone v ((skipRank_strictMono r).monotone hi))
  have hf_opt := parallelVCG_isNoOutsideOptimal N hpar cap hcap hcard v
  rw [hτ_eq, vcgPayment_eq_sum_latency_diff hf_opt u hf_m, ← Equiv.sum_comp uEqM]
  let term (j : ℕ) : ℝ := if hj : j + 1 < K then v (parallelSortedUserEquiv v ⟨j + 1, hj⟩) *
    (parallelSlotLat N.latency s t cap (parallelRankSlot hcard ⟨j + 1, hj⟩) -
      parallelSlotLat N.latency s t cap (parallelRankSlot hcard ⟨j, lt_trans (lt_add_one j) hj⟩))
    else 0
  refine Eq.symm (((Finset.sum_congr rfl fun i _ ↦ ?_).trans
    (Fin.sum_univ_eq_sum_range (fun j ↦ if j < r.1 then 0 else term j) (K - 1))).trans ?_)
  · have hsel_f := (eq_selectedPath_of_eq_one hf_opt.to_isNoOutsideFeasible.to_isBinaryFlow
      hf_opt.to_isNoOutsideFeasible.to_isUnitSumFlow
      (P := TauCeti.SimplePath.single
        (parallelSlotEdge N.latency s t cap (parallelRankSlot hcard (skipRank r i))) hpar.1)
      (by
        rw [parallelVCGFlow_of_nonneg N s t hpar cap hcap hcard hv]
        have hu_symm : (parallelSortedUserEquiv v).symm (uEqM i).1 = skipRank r i :=
          (parallelSortedUserEquiv v).symm_apply_apply _
        dsimp only [parallelSlotFlowOfEquiv]; rw [hu_symm]; simp)).symm
    have hsel_m : selectedPath f_minus hf_m.to_isNoOutsideFeasible.to_isBinaryFlow
        hf_m.to_isNoOutsideFeasible.to_isUnitSumFlow (uEqM i) =
        TauCeti.SimplePath.single
          (parallelSlotEdge N.latency s t cap (parallelRankSlot hKC_m i)) hpar.1 :=
      (eq_selectedPath_of_eq_one hf_m.to_isNoOutsideFeasible.to_isBinaryFlow
        hf_m.to_isNoOutsideFeasible.to_isUnitSumFlow
        (by simp [f_minus, parallelSlotFlowOfEquiv])).symm
    rw [hsel_f, hsel_m, walkCost_single, walkCost_single]
    change v (parallelSortedUserEquiv v (skipRank r i)) *
      (parallelSlotLat N.latency s t cap (parallelRankSlot hcard (skipRank r i)) -
        parallelSlotLat N.latency s t cap (parallelRankSlot hKC_m i)) = _
    by_cases hlt : i.1 < r.1
    · have hskip : parallelRankSlot hcard (skipRank r i) = parallelRankSlot hKC_m i := by
        ext; simp [skipRank, hlt]
      simp [hlt, hskip]
    · have hi1 : i.1 + 1 < K := by have := i.2; have := r.2; omega
      have hskip : skipRank r i = ⟨i.1 + 1, hi1⟩ := by simp only [skipRank, hlt, ↓reduceIte]
      simp only [hlt, ↓reduceIte, hskip, term, hi1, ↓reduceDIte]
  · symm; dsimp only [parallelSlotPrice]
    change ∑ j ∈ Ico r.1 (K - 1), term j = ∑ j ∈ range (K - 1), _
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans
      (Finset.sum_subset (fun j hj ↦ mem_range.mpr (mem_Ico.mp hj).2) fun j hj hnot ↦ ?_)
    · simp [not_lt.mpr (mem_Ico.mp hj).1]
    · have := mem_range.mp hj; simp [(by simp only [mem_Ico] at hnot; omega : j < r.1)]

/-- Combined characterization of VCG preference elicitation and market-clearing tolls on parallel
road networks with integral capacities: optimality, dominant-strategy truthfulness, and routed-edge
agreement between VCG payments and market-clearing tolls for `v ≥ 0`. -/
theorem parallelVCG_truthful_marketClearing_exists [Fintype V] [∀ a b, Fintype (Q a b)]
    {U : Type*} [Fintype U] [DecidableEq U] (N : RoadNetwork V Q) {s t : V}
    (hpar : IsParallelGraph Q s t) (cap : Q s t → ℕ)
    (hcap : ∀ e : Q s t, N.capacity e = (cap e : ℝ))
    (hcard : Fintype.card U ≤ ∑ e : Q s t, cap e) :
    (∀ v' : U → ℝ,
      IsNoOutsideOptimal N (fun _ ↦ (s, t)) v' (parallelVCGFlow N s t hpar cap hcap hcard v')) ∧
    (∀ (v : U → ℝ) (u : U) (v_rep : ℝ),
      userLatencyCost N.latency v (parallelVCGFlow N s t hpar cap hcap hcard v) u +
        vcgPayment N (fun _ ↦ (s, t)) v (parallelVCGFlow N s t hpar cap hcap hcard v) u ≤
      userLatencyCost N.latency v
        (parallelVCGFlow N s t hpar cap hcap hcard (Function.update v u v_rep)) u +
        vcgPayment N (fun _ ↦ (s, t)) (Function.update v u v_rep)
          (parallelVCGFlow N s t hpar cap hcap hcard (Function.update v u v_rep)) u) ∧
    (∀ v : U → ℝ, (∀ u, 0 ≤ v u) →
      IsNoOutsideMarketClearing N (fun _ ↦ (s, t)) v
        (parallelVCGTolls N s t cap hcard v) (parallelVCGFlow N s t hpar cap hcap hcard v) ∧
      ∀ (u : U) (e : Q s t),
        parallelVCGFlow N s t hpar cap hcap hcard v u (TauCeti.SimplePath.single e hpar.1) = 1 →
          parallelVCGTolls N s t cap hcard v e =
            vcgPayment N (fun _ ↦ (s, t)) v (parallelVCGFlow N s t hpar cap hcap hcard v) u) :=
  ⟨parallelVCG_isNoOutsideOptimal N hpar cap hcap hcard,
    vcg_dominant_strategy_truthful (parallelVCGFlow N s t hpar cap hcap hcard)
      (parallelVCG_isNoOutsideOptimal N hpar cap hcap hcard),
    fun v hv ↦ ⟨parallelVCG_isNoOutsideMarketClearing N hpar cap hcap hcard v hv,
      parallelVCGTolls_eq_vcgPayment N hpar cap hcap hcard v hv⟩⟩

end ParallelVCG

/-! ### Non-degenerate three-user, two-edge parallel VCG witness -/

/-- Non-vacuity witness on a three-user (`Fin 3`, `v = ![5, 3, 1]`), two-edge (`TwoParallelEdge`,
capacities `(2, 2)`, latencies `(1, 4)`) parallel network with exact VCG tolls `(3, 0)`. -/
theorem exists_parallel_threeUser_twoEdge_vcg_witness :
    ∃ (N : RoadNetwork Bool TwoParallelEdge) (hpar : IsParallelGraph TwoParallelEdge false true)
      (cap : TwoParallelEdge false true → ℕ)
      (hcap : ∀ e : TwoParallelEdge false true, N.capacity e = (cap e : ℝ))
      (hcard : Fintype.card (Fin 3) ≤ ∑ e : TwoParallelEdge false true, cap e) (v : Fin 3 → ℝ),
      v = ![5, 3, 1] ∧ cap .express = 2 ∧ cap .localRd = 2 ∧
      N.latency TwoParallelEdge.express = 1 ∧ N.latency TwoParallelEdge.localRd = 4 ∧
      IsNoOutsideMarketClearing N (fun _ ↦ (false, true)) v
        (parallelVCGTolls N false true cap hcard v)
        (parallelVCGFlow N false true hpar cap hcap hcard v) ∧
      IsNoOutsideOptimal N (fun _ ↦ (false, true)) v
        (parallelVCGFlow N false true hpar cap hcap hcard v) ∧
      parallelVCGTolls N false true cap hcard v TwoParallelEdge.express = 3 ∧
      parallelVCGTolls N false true cap hcard v TwoParallelEdge.localRd = 0 ∧
      vcgPayment N (fun _ ↦ (false, true)) v
        (parallelVCGFlow N false true hpar cap hcap hcard v) 0 = 3 := by
  classical
  let capNat : TwoParallelEdge false true → ℕ | .express => 2 | .localRd => 2
  let N : RoadNetwork Bool TwoParallelEdge :=
    ⟨fun a b e ↦ match a, b, e with | false, true, .express => 2 | false, true, .localRd => 2,
     fun a b e ↦ match a, b, e with | false, true, .express => 1 | false, true, .localRd => 4,
     by rintro (_ | _) (_ | _) (_ | _) <;> norm_num,
     by rintro (_ | _) (_ | _) (_ | _) <;> norm_num⟩
  have hpar : IsParallelGraph TwoParallelEdge false true :=
    ⟨Bool.false_ne_true, fun a b ⟨e⟩ ↦ by cases a <;> cases b <;> cases e <;> exact ⟨rfl, rfl⟩⟩
  have hcap : ∀ e : TwoParallelEdge false true, N.capacity e = (capNat e : ℝ) := by
    rintro (_ | _) <;> norm_num [N, capNat]
  have huniv : (Finset.univ : Finset (TwoParallelEdge false true)) = {.express, .localRd} := by
    ext e; cases e <;> simp
  have hsum_cap : ∑ e : TwoParallelEdge false true, capNat e = 4 := by
    rw [huniv, Finset.sum_pair (by intro h; cases h)]; norm_num [capNat]
  have hcard : Fintype.card (Fin 3) ≤ ∑ e : TwoParallelEdge false true, capNat e := by
    rw [Fintype.card_fin, hsum_cap]; decide
  let v : Fin 3 → ℝ := ![5, 3, 1]
  have hv : ∀ u : Fin 3, 0 ≤ v u := fun u ↦ by fin_cases u <;> norm_num [v]
  have hce : Fintype.card (TwoParallelEdge false true) = 2 := by
    rw [← Finset.card_univ, huniv, Finset.card_pair (by intro h; cases h)]
  let m0 : Fin (Fintype.card (TwoParallelEdge false true)) := ⟨0, by omega⟩
  let m1 : Fin (Fintype.card (TwoParallelEdge false true)) := ⟨1, by omega⟩
  have hm0_eq : parallelSortedEdgeEquiv N.latency false true m0 = .express := by
    have hle := @parallelSortedEdgeEquiv_monotone _ _ N.latency false true _ m0 m1 (Nat.zero_le 1)
    dsimp only at hle
    rcases h0 : parallelSortedEdgeEquiv N.latency false true m0 with _ | _; · rfl
    rcases h1 : parallelSortedEdgeEquiv N.latency false true m1 with _ | _
    · rw [h0, h1] at hle; norm_num [N] at hle
    · exact absurd ((parallelSortedEdgeEquiv N.latency false true).injective (h0.trans h1.symm))
        (by simp [Fin.ext_iff, m0, m1])
  have hm0 : (parallelSortedEdgeEquiv N.latency false true).symm .express = m0 :=
    (parallelSortedEdgeEquiv N.latency false true).symm_apply_eq.mpr hm0_eq.symm
  have hm1 : (parallelSortedEdgeEquiv N.latency false true).symm .localRd = m1 := by
    have hne : (parallelSortedEdgeEquiv N.latency false true).symm .localRd ≠ m0 :=
      fun h ↦ by simp [← hm0] at h
    have h2 : ((parallelSortedEdgeEquiv N.latency false true).symm .localRd).1 < 2 :=
      hce ▸ ((parallelSortedEdgeEquiv N.latency false true).symm .localRd).2
    have hne0 : ((parallelSortedEdgeEquiv N.latency false true).symm .localRd).1 ≠ 0 :=
      Fin.val_ne_of_ne hne
    ext; dsimp [m1]; omega
  let u_exp : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := finCongr (Fintype.card_fin 3)
  have hsort_u : parallelSortedUserEquiv v = u_exp := by
    have hstr : StrictAnti (v ∘ u_exp) := fun ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ hlt ↦ by
      simp only [Fin.lt_def] at hlt; rw [Fintype.card_fin] at hr₁ hr₂
      interval_cases r₁ <;> interval_cases r₂ <;> first | omega | norm_num [u_exp, v]
    let σ := (parallelSortedUserEquiv v).trans u_exp.symm
    have heq : (v ∘ u_exp) ∘ σ = fun r ↦ v (parallelSortedUserEquiv v r) := by funext r; simp [σ]
    have hf1 : Antitone ((v ∘ u_exp) ∘ ⇑(Equiv.refl _)) := hstr.antitone
    have hfeq := Tuple.unique_antitone (heq ▸ parallelSortedUserEquiv_antitone v) hf1
    exact Equiv.ext fun r ↦ u_exp.symm_apply_eq.mp (hstr.injective (congrFun hfeq r))
  have hpref_exp : parallelPrefCap N.latency false true capNat
      ((parallelSortedEdgeEquiv N.latency false true).symm .express) = 0 := by
    rw [parallelPrefCap, hm0]; exact sum_eq_zero fun x hx ↦ absurd hx (by simp [Fin.lt_def, m0])
  have hpref_loc : parallelPrefCap N.latency false true capNat
      ((parallelSortedEdgeEquiv N.latency false true).symm .localRd) = 2 := by
    have hs := parallelPrefCap_succ_eq N.latency false true capNat m0 (by dsimp [m0]; omega)
    have hm1' : (⟨m0.1 + 1, _⟩ : Fin _) = m1 := rfl
    rw [hm1'] at hs; rw [hm1, hs, ← hm0, hpref_exp]; simp [capNat]
  have hsl_lat : ∀ j : Fin (∑ e : TwoParallelEdge false true, capNat e),
      parallelSlotLat N.latency false true capNat j = if j.1 < 2 then 1 else 4 := fun j ↦ by
    have hj4 : j.1 < 4 := hsum_cap ▸ j.2; by_cases hj2 : j.1 < 2
    · have he := (parallelSlotEdge_eq_iff N.latency false true capNat j .express).mpr
        ⟨by omega, by rw [hpref_exp]; exact hj2⟩
      simp [parallelSlotLat, he, hj2, N]
    · have he := (parallelSlotEdge_eq_iff N.latency false true capNat j .localRd).mpr
        ⟨by omega, by rw [hpref_loc]; dsimp [capNat]; omega⟩
      simp [parallelSlotLat, he, hj2, N]
  have hτ_exp : parallelVCGTolls N false true capNat hcard v .express = 3 := by
    rw [parallelVCGTolls, parallelTollsOfEquiv_apply_pos hcard N v _ .express (by decide),
      hpref_exp]; dsimp only [parallelSlotPrice]
    have hIco : Ico 0 (Fintype.card (Fin 3) - 1) = {0, 1} := by decide
    have hi0 : 0 + 1 < Fintype.card (Fin 3) := by decide
    have hi1 : 1 + 1 < Fintype.card (Fin 3) := by decide
    rw [hIco, Finset.sum_pair (by decide)]; simp only [hi0, hi1, ↓reduceDIte, hsl_lat, hsort_u]
    change v 1 * ((if (1 : ℕ) < 2 then (1 : ℝ) else 4) - (if (0 : ℕ) < 2 then 1 else 4)) +
      v 2 * ((if (2 : ℕ) < 2 then (1 : ℝ) else 4) - (if (1 : ℕ) < 2 then 1 else 4)) = 3
    norm_num [v]
  have hτ_loc : parallelVCGTolls N false true capNat hcard v .localRd = 0 := by
    rw [parallelVCGTolls, parallelTollsOfEquiv_apply_pos hcard N v _ .localRd (by decide),
      hpref_loc]; simp [parallelSlotPrice]
  have hr : parallelVCGFlow N false true hpar capNat hcap hcard v 0
      (TauCeti.SimplePath.single .express hpar.1) = 1 := by
    rw [parallelVCGFlow_of_nonneg N false true hpar capNat hcap hcard hv]
    let j0 := parallelRankSlot hcard ((parallelSortedUserEquiv v).symm 0)
    have hr0 : j0.1 = 0 := by dsimp [j0]; rw [hsort_u]; rfl
    have he0 := (parallelSlotEdge_eq_iff N.latency false true capNat j0 .express).mpr
      ⟨by omega, by rw [hpref_exp, hr0]; decide⟩
    simp [parallelSlotFlowOfEquiv, j0, he0]
  exact ⟨N, hpar, capNat, hcap, hcard, v, rfl, rfl, rfl, rfl, rfl,
    parallelVCG_isNoOutsideMarketClearing N hpar capNat hcap hcard v hv,
    parallelVCG_isNoOutsideOptimal N hpar capNat hcap hcard v, hτ_exp, hτ_loc,
    (parallelVCGTolls_eq_vcgPayment N hpar capNat hcap hcard v hv 0 .express hr).symm.trans hτ_exp⟩
end Papers.arxiv_2203_17150
