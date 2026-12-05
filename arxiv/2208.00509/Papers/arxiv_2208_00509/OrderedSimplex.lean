module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Barria, Carlos Martinez-Ranero,
   "Autohomeomorphisms of the finite powers of the double arrow", arXiv:2208.00509,
   https://arxiv.org/abs/2208.00509. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Hyperspace.FiniteSubset

/-!
# Ordered Simplices and Ganea's Quotient Homeomorphism

This module defines the ordered $m$-simplex $\Delta_m(X) = \{x \in {}^m X : \forall i \le j,\,
x(i) \le x(j)\}$ (`OrderedSimplex`), the canonical surjection $\rho : \Delta_m(X) \to
\mathcal{F}_m(X)$ (`orderedSimplexToFiniteSubsets`), Ganea's quotient homeomorphism
$\Delta_m(X)/\!\sim \;\simeq_t \mathcal{F}_m(X)$ for compact Hausdorff linearly ordered spaces
(`ganeaHomeomorphOfCompactT2`, `Proposition 3.1`), and the direct homeomorphism
$\Delta_2(X) \simeq_t \mathcal{F}_2(X)$ for any linearly ordered space with an order-closed
topology (`ganeaHomeomorphTwo`).

## Main declarations

- `Papers.arxiv_2208_00509.OrderedSimplex`: the ordered $m$-simplex $\Delta_m(X)$.
- `Papers.arxiv_2208_00509.orderedSimplexToFiniteSubsets`: the canonical surjection
  $\rho : \Delta_m(X) \to \mathcal{F}_m(X)$ ($m \ge 1$).
- `Papers.arxiv_2208_00509.ganeaHomeomorphOfCompactT2`: Ganea's homeomorphism
  $\Delta_m(X)/\!\sim \;\simeq_t \mathcal{F}_m(X)$ (`Proposition 3.1`).
- `Papers.arxiv_2208_00509.ganeaHomeomorphTwo`: the homeomorphism
  $\Delta_2(X) \simeq_t \mathcal{F}_2(X)$ for order-closed linearly ordered spaces.

## Source correspondence

- `main.tex` Section 3 (`lines 241–249`): `OrderedSimplex`,
  `orderedSimplexToFiniteSubsets`, `ganeaHomeomorphOfCompactT2`.
- `main.tex` Section 4 (`line 400`, `Corollary 4.4`): `ganeaHomeomorphTwo`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_00509

open Filter Set Topology TopologicalSpace

/-! ### Ordered Simplices and Ganea's Quotient Homeomorphism (`Proposition 3.1`) -/

section OrderedSimplex

/-- The ordered $m$-simplex $\Delta_m(X) = \{x \in {}^m X : \forall i \le j,\, x(i) \le x(j)\}$. -/
@[ext]
structure OrderedSimplex (X : Type*) [Preorder X] (m : ℕ) where
  /-- Underlying $m$-tuple of points in $X$. -/
  toFun : Fin m → X
  /-- Monotonicity condition $i \le j \implies x(i) \le x(j)$. -/
  monotone' : Monotone toFun

lemma OrderedSimplex.toFun_injective {X : Type*} [Preorder X] {m : ℕ} :
    Function.Injective (OrderedSimplex.toFun (X := X) (m := m)) :=
  fun _ _ h ↦ OrderedSimplex.ext h

instance OrderedSimplex.instTopologicalSpace (X : Type*) [Preorder X] [TopologicalSpace X]
    (m : ℕ) : TopologicalSpace (OrderedSimplex X m) :=
  TopologicalSpace.induced OrderedSimplex.toFun inferInstance

theorem OrderedSimplex.isEmbedding_toFun {X : Type*} [Preorder X] [TopologicalSpace X]
    (m : ℕ) : Topology.IsEmbedding (OrderedSimplex.toFun (X := X) (m := m)) :=
  ⟨⟨rfl⟩, OrderedSimplex.toFun_injective⟩

/-- The canonical surjection $\rho : \Delta_m(X) \to \mathcal{F}_m(X)$ ($m \ge 1$) sending a
non-decreasing $m$-tuple to its underlying finite nonempty set of cardinality $\le m$. -/
@[expose] def orderedSimplexToFiniteSubsets {X : Type*} [Preorder X] {m : ℕ} (hm : 1 ≤ m)
    (x : OrderedSimplex X m) : FiniteSubsets X m :=
  ⟨Set.range x.toFun, Set.finite_range x.toFun, ⟨x.toFun ⟨0, hm⟩, Set.mem_range_self _⟩, by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp)⟩

@[simp, grind =]
lemma coe_orderedSimplexToFiniteSubsets {X : Type*} [Preorder X] {m : ℕ} (hm : 1 ≤ m)
    (x : OrderedSimplex X m) :
    (orderedSimplexToFiniteSubsets hm x : Set X) = Set.range x.toFun := rfl

/-- Over an order-closed topological space, $\Delta_m(X)$ is closed in ${}^m X$. -/
theorem isClosed_orderedSimplex (X : Type*) [Preorder X] [TopologicalSpace X]
    [OrderClosedTopology X] (m : ℕ) :
    IsClosed {x : Fin m → X | Monotone x} := by
  have heq : {x : Fin m → X | Monotone x} =
      ⋂ (p : {p : Fin m × Fin m // p.1 ≤ p.2}), {x : Fin m → X | x p.1.1 ≤ x p.1.2} := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_iInter, Subtype.forall, Prod.forall]
    exact Iff.rfl
  rw [heq]
  exact isClosed_iInter fun p ↦ isClosed_le (continuous_apply p.1.1) (continuous_apply p.1.2)

theorem OrderedSimplex.isClosedEmbedding_toFun (X : Type*) [Preorder X] [TopologicalSpace X]
    [OrderClosedTopology X] (m : ℕ) :
    Topology.IsClosedEmbedding (OrderedSimplex.toFun (X := X) (m := m)) := by
  refine ⟨OrderedSimplex.isEmbedding_toFun (X := X) m, ?_⟩
  have hrange : Set.range (OrderedSimplex.toFun (X := X) (m := m)) =
      {x : Fin m → X | Monotone x} := by
    ext x
    exact ⟨fun ⟨s, hs⟩ ↦ hs ▸ s.monotone', fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  rw [hrange]
  exact isClosed_orderedSimplex X m

instance OrderedSimplex.instCompactSpace (X : Type*) [Preorder X] [TopologicalSpace X]
    [OrderClosedTopology X] [CompactSpace X] (m : ℕ) :
    CompactSpace (OrderedSimplex X m) :=
  (OrderedSimplex.isClosedEmbedding_toFun X m).compactSpace

/-- Continuity of $\rho : \Delta_m(X) \to \mathcal{F}_m(X)$ in the Vietoris topology. -/
theorem continuous_orderedSimplexToFiniteSubsets {X : Type*} [Preorder X] [TopologicalSpace X]
    {m : ℕ} (hm : 1 ≤ m) :
    Continuous (orderedSimplexToFiniteSubsets (X := X) hm) := by
  rw [(FiniteSubsets.isTopologicalBasis_vietorisBasis hm).continuous_iff]
  rintro _ ⟨k, hk1, hkm, U, hU, rfl⟩
  have hpre : orderedSimplexToFiniteSubsets (X := X) hm ⁻¹'
      FiniteSubsets.vietorisBasic (n := m) U =
      (⋂ i : Fin m, (fun x : OrderedSimplex X m ↦ x.toFun i) ⁻¹' (⋃ j, U j)) ∩
      (⋂ j : Fin k, ⋃ i : Fin m, (fun x : OrderedSimplex X m ↦ x.toFun i) ⁻¹' U j) := by
    ext x
    simp only [Set.mem_preimage, FiniteSubsets.mem_vietorisBasic_iff,
      coe_orderedSimplexToFiniteSubsets, Set.range_subset_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_iUnion, Set.Nonempty, Set.mem_range, exists_exists_eq_and]
  rw [hpre]
  have hcoord : ∀ i : Fin m, Continuous (fun x : OrderedSimplex X m ↦ x.toFun i) := fun i ↦
    (continuous_apply i).comp (OrderedSimplex.isEmbedding_toFun (X := X) m).continuous
  exact (isOpen_iInter_of_finite fun i ↦ (isOpen_iUnion hU).preimage (hcoord i)).inter
    (isOpen_iInter_of_finite fun j ↦ isOpen_iUnion fun i ↦ (hU j).preimage (hcoord i))

/-- Sorted list of elements of a `Finset` in a linear order, constructed by repeatedly extracting
`Finset.min'`. -/
private def finsetSortedList {X : Type*} [LinearOrder X] : Finset X → List X
  | F =>
    if h : F.Nonempty then
      have _hcard_lt : (F.erase (F.min' h)).card < F.card :=
        Finset.card_erase_lt_of_mem (F.min'_mem h)
      F.min' h :: finsetSortedList (F.erase (F.min' h))
    else
      []
termination_by F => F.card

private lemma finsetSortedList_empty {X : Type*} [LinearOrder X] :
    finsetSortedList (∅ : Finset X) = [] := by
  rw [finsetSortedList]
  simp

private lemma finsetSortedList_nonempty {X : Type*} [LinearOrder X]
    {F : Finset X} (hne : F.Nonempty) :
    finsetSortedList F = F.min' hne :: finsetSortedList (F.erase (F.min' hne)) := by
  rw [finsetSortedList]
  simp only [hne, ↓reduceDIte]

private lemma finsetSortedList_induction {X : Type*} [LinearOrder X]
    {P : Finset X → Prop} (hempty : P ∅)
    (hstep : ∀ (F : Finset X) (hne : F.Nonempty), P (F.erase (F.min' hne)) → P F)
    (F : Finset X) : P F := by
  induction hcard : F.card generalizing F with
  | zero =>
    obtain rfl : F = ∅ := Finset.card_eq_zero.mp hcard
    exact hempty
  | succ k ih =>
    have hne : F.Nonempty := Finset.card_pos.mp (by omega)
    refine hstep F hne (ih _ ?_)
    rw [Finset.card_erase_of_mem (F.min'_mem hne), hcard]
    omega

private lemma mem_finsetSortedList {X : Type*} [LinearOrder X] (F : Finset X) (z : X) :
    z ∈ finsetSortedList F ↔ z ∈ F := by
  refine finsetSortedList_induction
    (P := fun G ↦ z ∈ finsetSortedList G ↔ z ∈ G)
    (by rw [finsetSortedList_empty]; simp) (fun G hne ih ↦ ?_) F
  rw [finsetSortedList_nonempty hne, List.mem_cons, ih, Finset.mem_erase]
  exact ⟨fun h ↦ h.elim (· ▸ G.min'_mem hne) And.right,
    fun hz ↦ by_cases (fun hmin : z = G.min' hne ↦ .inl hmin) (fun hmin ↦ .inr ⟨hmin, hz⟩)⟩

private lemma length_finsetSortedList {X : Type*} [LinearOrder X] (F : Finset X) :
    (finsetSortedList F).length = F.card := by
  refine finsetSortedList_induction
    (P := fun G ↦ (finsetSortedList G).length = G.card)
    (by rw [finsetSortedList_empty]; simp) (fun G hne ih ↦ ?_) F
  rw [finsetSortedList_nonempty hne, List.length_cons, ih,
    Finset.card_erase_add_one (G.min'_mem hne)]

private lemma pairwise_finsetSortedList {X : Type*} [LinearOrder X] (F : Finset X) :
    (finsetSortedList F).Pairwise (· ≤ ·) := by
  refine finsetSortedList_induction
    (P := fun G ↦ (finsetSortedList G).Pairwise (· ≤ ·))
    (by rw [finsetSortedList_empty]; simp) (fun G hne ih ↦ ?_) F
  rw [finsetSortedList_nonempty hne]
  refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, ih⟩
  rw [mem_finsetSortedList, Finset.mem_erase] at hz
  exact G.min'_le z hz.2

/-- Surjectivity of $\rho : \Delta_m(X) \to \mathcal{F}_m(X)$ over a linear order. -/
theorem surjective_orderedSimplexToFiniteSubsets {X : Type*} [LinearOrder X] {m : ℕ} (hm : 1 ≤ m) :
    Function.Surjective (orderedSimplexToFiniteSubsets (X := X) hm) := by
  intro A
  have hfin : (A : Set X).Finite := A.finite
  let F : Finset X := hfin.toFinset
  let l : List X := finsetSortedList F
  have hl_len : l.length = (A : Set X).ncard := by
    rw [length_finsetSortedList, ← Set.ncard_coe_finset F, Set.Finite.coe_toFinset]
  have hl_pos : 0 < l.length := hl_len ▸ A.ncard_pos
  have hl_le : l.length ≤ m := hl_len ▸ A.ncard_le
  have hl_sorted : l.Pairwise (· ≤ ·) := pairwise_finsetSortedList F
  let idx : Fin m → Fin l.length := fun i ↦ ⟨min i.1 (l.length - 1), by omega⟩
  have hidx_mono : Monotone idx := fun i j hij ↦ by
    change min i.1 (l.length - 1) ≤ min j.1 (l.length - 1)
    omega
  let x : OrderedSimplex X m :=
    ⟨fun i ↦ l[idx i], fun i j hij ↦ hl_sorted.rel_get_of_le (hidx_mono hij)⟩
  refine ⟨x, FiniteSubsets.ext ?_⟩
  ext z
  simp only [x]
  constructor
  · rintro ⟨i, rfl⟩
    exact hfin.mem_toFinset.mp ((mem_finsetSortedList F _).mp (List.getElem_mem _))
  · intro hz
    have hz_mem : z ∈ l := (mem_finsetSortedList F z).mpr (hfin.mem_toFinset.mpr hz)
    obtain ⟨k, hk_lt, rfl⟩ := List.getElem_of_mem hz_mem
    have hkm : k < m := hk_lt.trans_le hl_le
    refine ⟨⟨k, hkm⟩, ?_⟩
    have hidx_eq : idx ⟨k, hkm⟩ = ⟨k, hk_lt⟩ := by
      ext
      simp only [idx]
      omega
    simp [hidx_eq]

/-- Ganea's quotient homeomorphism (`Proposition 3.1`): for any compact Hausdorff linear order $X$
(such as `DoubleArrow`) and $m \ge 1$, the quotient $\Delta_m(X)/\!\sim$ is homeomorphic to
$\mathcal{F}_m(X)$. -/
noncomputable def ganeaHomeomorphOfCompactT2 {X : Type*} [LinearOrder X] [TopologicalSpace X]
    [OrderClosedTopology X] [CompactSpace X] [T2Space X] {m : ℕ} (hm : 1 ≤ m) :
    Quotient (Setoid.ker (orderedSimplexToFiniteSubsets (X := X) hm)) ≃ₜ FiniteSubsets X m :=
  have hcont : Continuous (orderedSimplexToFiniteSubsets (X := X) hm) :=
    continuous_orderedSimplexToFiniteSubsets hm
  have hquot : Topology.IsQuotientMap (orderedSimplexToFiniteSubsets (X := X) hm) :=
    hcont.isClosedMap.isQuotientMap hcont (surjective_orderedSimplexToFiniteSubsets hm)
  Topology.IsQuotientMap.homeomorph
    (f := (⟨orderedSimplexToFiniteSubsets (X := X) hm, hcont⟩ :
      C(OrderedSimplex X m, FiniteSubsets X m))) hquot

/-- For $m = 2$ and any linear order $X$ with an order-closed topology (such as `SorgenfreyLine`
or `SorgenfreyUnitInterval`), $\rho : \Delta_2(X) \to \mathcal{F}_2(X)$ is a bijection and a
homeomorphism $\Delta_2(X) \simeq_t \mathcal{F}_2(X)$. -/
noncomputable def ganeaHomeomorphTwo {X : Type*} [LinearOrder X] [TopologicalSpace X]
    [OrderClosedTopology X] :
    OrderedSimplex X 2 ≃ₜ FiniteSubsets X 2 := by
  have hm : 1 ≤ 2 := by decide
  have hinj : Function.Injective (orderedSimplexToFiniteSubsets (X := X) hm) := by
    intro x y hxy
    have hset : Set.range x.toFun = Set.range y.toFun := congrArg SetLike.coe hxy
    have hx01 : x.toFun 0 ≤ x.toFun 1 := x.monotone' (by decide)
    have hy01 : y.toFun 0 ≤ y.toFun 1 := y.monotone' (by decide)
    have h0 : x.toFun 0 = y.toFun 0 := by
      have h1 : x.toFun 0 ∈ Set.range y.toFun := hset ▸ Set.mem_range_self 0
      have h2 : y.toFun 0 ∈ Set.range x.toFun := hset.symm ▸ Set.mem_range_self 0
      rcases h1 with ⟨i, hi⟩
      rcases h2 with ⟨j, hj⟩
      fin_cases i <;> fin_cases j <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hi hj
      · exact hi.symm
      · exact hi.symm
      · exact hj
      · exact le_antisymm (hj ▸ hx01) (hi ▸ hy01)
    have h1 : x.toFun 1 = y.toFun 1 := by
      have ha : x.toFun 1 ∈ Set.range y.toFun := hset ▸ Set.mem_range_self 1
      have hb : y.toFun 1 ∈ Set.range x.toFun := hset.symm ▸ Set.mem_range_self 1
      rcases ha with ⟨i, hi⟩
      rcases hb with ⟨j, hj⟩
      fin_cases i <;> fin_cases j <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hi hj
      · exact le_antisymm (hi ▸ hy01) (hj ▸ hx01)
      · exact hj
      · exact hi.symm
      · exact hi.symm
    ext i
    fin_cases i <;> assumption
  let e : OrderedSimplex X 2 ≃ FiniteSubsets X 2 :=
    Equiv.ofBijective _ ⟨hinj, surjective_orderedSimplexToFiniteSubsets hm⟩
  refine {
    toEquiv := e
    continuous_toFun := continuous_orderedSimplexToFiniteSubsets hm
    continuous_invFun := ?_
  }
  rw [continuous_iff_continuousAt]
  intro A
  obtain ⟨x, rfl⟩ := surjective_orderedSimplexToFiniteSubsets hm A
  have he_symm : ∀ y : OrderedSimplex X 2, e.symm (orderedSimplexToFiniteSubsets hm y) = y :=
    fun y ↦ e.symm_apply_apply y
  have hxeq : (⇑e.symm) (orderedSimplexToFiniteSubsets hm x) = x := he_symm x
  change ContinuousAt (⇑e.symm) (orderedSimplexToFiniteSubsets hm x)
  rw [show orderedSimplexToFiniteSubsets hm x = orderedSimplexToFiniteSubsets hm x from rfl]
  have hgoal : ContinuousAt (⇑e.symm) (orderedSimplexToFiniteSubsets hm x) ↔
      Tendsto (fun A ↦ (e.symm A).toFun) (𝓝 (orderedSimplexToFiniteSubsets hm x))
        (𝓝 (e.symm (orderedSimplexToFiniteSubsets hm x)).toFun) :=
    (OrderedSimplex.isEmbedding_toFun (X := X) 2).continuousAt_iff
  rw [hgoal, hxeq, tendsto_pi_nhds]
  intro i
  rw [Filter.tendsto_def]
  intro W hW
  obtain ⟨W₀, hW₀W, hW₀open, hxW₀⟩ := mem_nhds_iff.mp hW
  rcases lt_or_eq_of_le (x.monotone' (by decide : (0 : Fin 2) ≤ 1)) with hlt | heq'
  · by_cases hmid : ∃ m : X, x.toFun 0 < m ∧ m < x.toFun 1
    · obtain ⟨m, hm0, hm1⟩ := hmid
      fin_cases i
      · let U := W₀ ∩ Set.Iio m
        let V := Set.Ioi m
        have hU : IsOpen U := hW₀open.inter isOpen_Iio
        have hV : IsOpen V := isOpen_Ioi
        have hBopen : IsOpen (FiniteSubsets.vietorisBasic (n := 2) ![U, V]) :=
          (FiniteSubsets.isTopologicalBasis_vietorisBasis hm).isOpen
            ⟨2, by decide, le_rfl, ![U, V], Fin.forall_fin_two.mpr ⟨hU, hV⟩, rfl⟩
        have hxB : orderedSimplexToFiniteSubsets hm x ∈
            FiniteSubsets.vietorisBasic (n := 2) ![U, V] := by
          rw [FiniteSubsets.mem_vietorisBasic_iff]
          refine ⟨?_, fun j ↦ ?_⟩
          · rintro z ⟨k, rfl⟩
            fin_cases k
            · exact Set.mem_iUnion.mpr ⟨0, hxW₀, hm0⟩
            · exact Set.mem_iUnion.mpr ⟨1, hm1⟩
          · fin_cases j
            · exact ⟨x.toFun 0, ⟨0, rfl⟩, hxW₀, hm0⟩
            · exact ⟨x.toFun 1, ⟨1, rfl⟩, hm1⟩
        filter_upwards [hBopen.mem_nhds hxB] with B hB
        obtain ⟨y, rfl⟩ := surjective_orderedSimplexToFiniteSubsets hm B
        rw [Set.mem_preimage, he_symm]
        rw [FiniteSubsets.mem_vietorisBasic_iff] at hB
        obtain ⟨z, ⟨k, rfl⟩, hzU⟩ := hB.2 0
        fin_cases k
        · exact hW₀W hzU.1
        · have hy0 : y.toFun 0 ∈ U ∪ V := by
            have := hB.1 ⟨0, rfl⟩
            simpa [Fin.exists_fin_two] using this
          rcases hy0 with hy0U | hy0V
          · exact hW₀W hy0U.1
          · exfalso
            have h01 : y.toFun 0 ≤ y.toFun 1 := y.monotone' (by decide)
            exact lt_irrefl m (hy0V.trans (h01.trans_lt hzU.2))
      · let U := Set.Iio m
        let V := W₀ ∩ Set.Ioi m
        have hU : IsOpen U := isOpen_Iio
        have hV : IsOpen V := hW₀open.inter isOpen_Ioi
        have hBopen : IsOpen (FiniteSubsets.vietorisBasic (n := 2) ![U, V]) :=
          (FiniteSubsets.isTopologicalBasis_vietorisBasis hm).isOpen
            ⟨2, by decide, le_rfl, ![U, V], Fin.forall_fin_two.mpr ⟨hU, hV⟩, rfl⟩
        have hxB : orderedSimplexToFiniteSubsets hm x ∈
            FiniteSubsets.vietorisBasic (n := 2) ![U, V] := by
          rw [FiniteSubsets.mem_vietorisBasic_iff]
          refine ⟨?_, fun j ↦ ?_⟩
          · rintro z ⟨k, rfl⟩
            fin_cases k
            · exact Set.mem_iUnion.mpr ⟨0, hm0⟩
            · exact Set.mem_iUnion.mpr ⟨1, hxW₀, hm1⟩
          · fin_cases j
            · exact ⟨x.toFun 0, ⟨0, rfl⟩, hm0⟩
            · exact ⟨x.toFun 1, ⟨1, rfl⟩, hxW₀, hm1⟩
        filter_upwards [hBopen.mem_nhds hxB] with B hB
        obtain ⟨y, rfl⟩ := surjective_orderedSimplexToFiniteSubsets hm B
        rw [Set.mem_preimage, he_symm]
        rw [FiniteSubsets.mem_vietorisBasic_iff] at hB
        obtain ⟨z, ⟨k, rfl⟩, hzV⟩ := hB.2 1
        fin_cases k
        · have hy1 : y.toFun 1 ∈ U ∪ V := by
            have := hB.1 ⟨1, rfl⟩
            simpa [Fin.exists_fin_two] using this
          rcases hy1 with hy1U | hy1V
          · exfalso
            have h01 : y.toFun 0 ≤ y.toFun 1 := y.monotone' (by decide)
            exact lt_irrefl m (hzV.2.trans (h01.trans_lt hy1U))
          · exact hW₀W hy1V.1
        · exact hW₀W hzV.1
    · push Not at hmid
      fin_cases i
      · let U := W₀ ∩ Set.Iio (x.toFun 1)
        let V := Set.Ioi (x.toFun 0)
        have hU : IsOpen U := hW₀open.inter isOpen_Iio
        have hV : IsOpen V := isOpen_Ioi
        have hBopen : IsOpen (FiniteSubsets.vietorisBasic (n := 2) ![U, V]) :=
          (FiniteSubsets.isTopologicalBasis_vietorisBasis hm).isOpen
            ⟨2, by decide, le_rfl, ![U, V], Fin.forall_fin_two.mpr ⟨hU, hV⟩, rfl⟩
        have hxB : orderedSimplexToFiniteSubsets hm x ∈
            FiniteSubsets.vietorisBasic (n := 2) ![U, V] := by
          rw [FiniteSubsets.mem_vietorisBasic_iff]
          refine ⟨?_, fun j ↦ ?_⟩
          · rintro z ⟨k, rfl⟩
            fin_cases k
            · exact Set.mem_iUnion.mpr ⟨0, hxW₀, hlt⟩
            · exact Set.mem_iUnion.mpr ⟨1, hlt⟩
          · fin_cases j
            · exact ⟨x.toFun 0, ⟨0, rfl⟩, hxW₀, hlt⟩
            · exact ⟨x.toFun 1, ⟨1, rfl⟩, hlt⟩
        filter_upwards [hBopen.mem_nhds hxB] with B hB
        obtain ⟨y, rfl⟩ := surjective_orderedSimplexToFiniteSubsets hm B
        rw [Set.mem_preimage, he_symm]
        rw [FiniteSubsets.mem_vietorisBasic_iff] at hB
        obtain ⟨z, ⟨k, rfl⟩, hzU⟩ := hB.2 0
        fin_cases k
        · exact hW₀W hzU.1
        · have hy0 : y.toFun 0 ∈ U ∪ V := by
            have := hB.1 ⟨0, rfl⟩
            simpa [Fin.exists_fin_two] using this
          rcases hy0 with hy0U | hy0V
          · exact hW₀W hy0U.1
          · exfalso
            have h01 : y.toFun 0 ≤ y.toFun 1 := y.monotone' (by decide)
            exact not_lt_of_ge (hmid (y.toFun 0) hy0V) (h01.trans_lt hzU.2)
      · let U := Set.Iio (x.toFun 1)
        let V := W₀ ∩ Set.Ioi (x.toFun 0)
        have hU : IsOpen U := isOpen_Iio
        have hV : IsOpen V := hW₀open.inter isOpen_Ioi
        have hBopen : IsOpen (FiniteSubsets.vietorisBasic (n := 2) ![U, V]) :=
          (FiniteSubsets.isTopologicalBasis_vietorisBasis hm).isOpen
            ⟨2, by decide, le_rfl, ![U, V], Fin.forall_fin_two.mpr ⟨hU, hV⟩, rfl⟩
        have hxB : orderedSimplexToFiniteSubsets hm x ∈
            FiniteSubsets.vietorisBasic (n := 2) ![U, V] := by
          rw [FiniteSubsets.mem_vietorisBasic_iff]
          refine ⟨?_, fun j ↦ ?_⟩
          · rintro z ⟨k, rfl⟩
            fin_cases k
            · exact Set.mem_iUnion.mpr ⟨0, hlt⟩
            · exact Set.mem_iUnion.mpr ⟨1, hxW₀, hlt⟩
          · fin_cases j
            · exact ⟨x.toFun 0, ⟨0, rfl⟩, hlt⟩
            · exact ⟨x.toFun 1, ⟨1, rfl⟩, hxW₀, hlt⟩
        filter_upwards [hBopen.mem_nhds hxB] with B hB
        obtain ⟨y, rfl⟩ := surjective_orderedSimplexToFiniteSubsets hm B
        rw [Set.mem_preimage, he_symm]
        rw [FiniteSubsets.mem_vietorisBasic_iff] at hB
        obtain ⟨z, ⟨k, rfl⟩, hzV⟩ := hB.2 1
        fin_cases k
        · have hy1 : y.toFun 1 ∈ U ∪ V := by
            have := hB.1 ⟨1, rfl⟩
            simpa [Fin.exists_fin_two] using this
          rcases hy1 with hy1U | hy1V
          · exfalso
            have h01 : y.toFun 0 ≤ y.toFun 1 := y.monotone' (by decide)
            exact not_lt_of_ge (hmid (y.toFun 1) (hzV.2.trans_le h01)) hy1U
          · exact hW₀W hy1V.1
        · exact hW₀W hzV.1
  · have hx0W₀ : x.toFun 0 ∈ W₀ := by
      fin_cases i
      · exact hxW₀
      · rw [heq']; exact hxW₀
    have hBopen : IsOpen (FiniteSubsets.vietorisBasic (n := 2) ![W₀]) :=
      (FiniteSubsets.isTopologicalBasis_vietorisBasis hm).isOpen
        ⟨1, by decide, hm, ![W₀], fun j ↦ by fin_cases j; exact hW₀open, rfl⟩
    have hxB : orderedSimplexToFiniteSubsets hm x ∈
        FiniteSubsets.vietorisBasic (n := 2) ![W₀] := by
      rw [FiniteSubsets.mem_vietorisBasic_iff]
      refine ⟨?_, fun j ↦ ?_⟩
      · rintro z ⟨k, rfl⟩
        fin_cases k
        · exact Set.mem_iUnion.mpr ⟨0, hx0W₀⟩
        · exact Set.mem_iUnion.mpr ⟨0, heq' ▸ hx0W₀⟩
      · fin_cases j
        exact ⟨x.toFun 0, ⟨0, rfl⟩, hx0W₀⟩
    filter_upwards [hBopen.mem_nhds hxB] with B hB
    obtain ⟨y, rfl⟩ := surjective_orderedSimplexToFiniteSubsets hm B
    rw [Set.mem_preimage, he_symm]
    rw [FiniteSubsets.mem_vietorisBasic_iff] at hB
    have hyi : y.toFun i ∈ W₀ := by
      have := hB.1 ⟨i, rfl⟩
      simpa using this
    exact hW₀W hyi

end OrderedSimplex

end Papers.arxiv_2208_00509
